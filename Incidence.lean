import Certificate
import Mathlib.Data.Fintype.BigOperators

/-!
Incidence for an oriented polygon dissection.

The two sides of each edge are traversed in opposite directions, keeping
the face being traced on the left. On the outside the exposed sides of
gap i go backwards from the next original mark to i. One extra dart
from i to the next original mark closes that walk. The successor
permutation records just local vertex and face incidences. No geometry
or numerical cancellation is included in this hypothesis.
-/
set_option autoImplicit false

open Finset
namespace GilbertPollak.Network

variable {V A I : Type*} {n : ℕ} (G : Network V A I n)

/-- Forward and reverse sides of all edges, plus one closing dart per gap. -/
abbrev Dart := (↥G.edges ⊕ ↥G.edges) ⊕ Fin (n + 1)

def dartFrom : G.Dart → A
  | .inl (.inl e) => G.source e
  | .inl (.inr e) => G.target e
  | .inr i => G.original i

def dartTo : G.Dart → A
  | .inl (.inl e) => G.target e
  | .inl (.inr e) => G.source e
  | .inr i => G.original (nextMark n i)

/-- An actual dual node or the gap label of a closing dart. -/
def dartFace : G.Dart → V ⊕ ℕ
  | .inl (.inl e) => .inl (G.left e)
  | .inl (.inr e) => .inl (G.right e)
  | .inr i => .inr i

def onGap : V ⊕ ℕ → ℕ → Prop
  | .inl f, j => G.exterior f j
  | .inr i, j => i = j

/-- Read the successor on each face boundary, and on each reversed
exposed arc with its closing dart. Distinct exterior dual leaves may
follow one another when they belong to the same original gap. -/
def Incidence : Prop :=
  ∃ σ : Equiv.Perm G.Dart, ∀ d,
    G.dartTo d = G.dartFrom (σ d) ∧
      (G.dartFace d = G.dartFace (σ d) ∨
       ∃ j, G.onGap (G.dartFace d) j ∧ G.onGap (G.dartFace (σ d)) j)

namespace Incidence
variable {G} {R : Type*}

private theorem value_on_gap (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j)
    (a : V ⊕ ℕ) (j : ℕ) (ha : G.onGap a j) : Sum.elim φ z a = z j := by
  cases a with
  | inl f => exact hz f j ha
  | inr i => exact congrArg z ha

variable [CommRing R]

private theorem closed_sum (h : G.Incidence)
    (p : A → R) (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j) :
    ∑ d : G.Dart, (p (G.dartFrom d) - p (G.dartTo d)) *
      Sum.elim φ z (G.dartFace d) = 0 := by
  obtain ⟨σ, hs⟩ := h
  let w (d : G.Dart) := Sum.elim φ z (G.dartFace d)
  have hw (d : G.Dart) : w d = w (σ d) := by
    rcases (hs d).2 with he | ⟨j, h₁, h₂⟩
    · exact congrArg (Sum.elim φ z) he
    · exact (value_on_gap φ z hz _ j h₁).trans (value_on_gap φ z hz _ j h₂).symm
  simp only [sub_mul, sum_sub_distrib]
  apply sub_eq_zero.mpr
  symm
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun d => p (G.dartFrom d) * w d))
  apply sum_congr rfl
  intro d _
  exact congrArg₂ (· * ·) (congrArg p (hs d).1) (hw d)

/-- Discrete integration by parts. The right side counts each gap once,
even when its exposed arc contains additional copies of terminals. -/
theorem sum_eq (h : G.Incidence) (p : A → R) (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j) :
    ∑ e ∈ G.edges, (p (G.source e) - p (G.target e)) *
      (φ (G.left e) - φ (G.right e)) =
    ∑ i ∈ range (n + 1), (p (G.original (nextMark n i)) - p (G.original i)) * z i := by
  have H := closed_sum h p φ z hz
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at H
  simp only [dartFrom, dartTo, dartFace, Sum.elim_inl, Sum.elim_inr] at H
  have he := eq_neg_of_add_eq_zero_left H
  rw [← sum_add_distrib, ← sum_neg_distrib] at he
  rw [← sum_coe_sort, ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro e _
    ring
  · apply sum_congr rfl
    intro i _
    ring

/-- A single exterior gap selected by an integer-valued potential gives
the incidence identity used in the connectivity argument. -/
theorem stokes (h : G.Incidence) : G.Stokes := by
  intro k hk χ ψ hψ
  rw [h.sum_eq χ ψ (fun j => if k = j then 1 else 0) hψ]
  have hm : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [sum_eq_single_of_mem k hm]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

end Incidence
end GilbertPollak.Network

#print axioms GilbertPollak.Network.Incidence.sum_eq
#print axioms GilbertPollak.Network.Incidence.stokes
