import Subdivision

/-!
This reduction uses a geometric hypothesis, with no assumption about
the outcome of rounding. Later files construct the required surface
for embedded minimizing layouts. See Inequality.lean for the result.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- The existence statement for the physical surface in sections 2 and 4.
The atlas, gap closures and boundary marks must admit cutting along any
finite family of pairwise disjoint open marked chords. -/
def HasCap (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : MetricSpace D) (_ : CompactSpace D) (A : Atlas D), Nonempty (Capped R A)

theorem bound_of_cap (R : Reciprocal a b P l) (h : HasCap R) :
    rho * mst (insert a P) ≤ l := by
  obtain ⟨D,md,cd,A,⟨C⟩⟩ := h
  exact C.bound

/-- Only minimizing, indecomposable terminal sets of size at least four
need a disk. One choice of root and reciprocal layout suffices. -/
def CapExistence : Prop :=
  ∀ T : Finset ℂ, Indecomposable T → 3 < T.card →
    ∃ (a : ℂ) (_ : a ∈ T) (b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)), HasCap R

/-- The reduction with Euclidean lengths, and the sole geometric
hypothesis displayed as an explicit argument. -/
theorem gilbert_pollak_of_caps (caps : CapExistence) (T : Finset ℂ) :
    (Real.sqrt 3 / 2) * mst T ≤ steiner T := by
  suffices Conjecture from this T
  apply full_reduction
  intro P _ _ h _ _ _
  by_cases small : P.card ≤ 3
  · exact steiner_ratio_card_le_three P small
  obtain ⟨a,ha,b,R,hR⟩ := caps P h (by omega)
  have H := bound_of_cap R hR
  rwa [insert_erase ha] at H

/-- A sufficient hypothesis with a minimizing tree
and reciprocal layout already constructed on the Lean side. -/
def CompleteLayouts : Prop :=
  ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T → a ∈ T → 3 < T.card →
    ∀ R : Reciprocal a b (T.erase a) (steiner T), HasCap R

theorem caps_of_layouts (complete : CompleteLayouts) : CapExistence := by
  intro T prime many
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,t⟩ := full_minimum prime ha (by omega)
  obtain ⟨R⟩ := t.reciprocal
  exact ⟨a,ha,b,R,complete T a b prime ha many R⟩

theorem gilbert_pollak_of_layouts (complete : CompleteLayouts) (T : Finset ℂ) :
    (Real.sqrt 3 / 2) * mst T ≤ steiner T :=
  gilbert_pollak_of_caps (caps_of_layouts complete) T

/-- No disk hypothesis is required to establish this necessary
condition on any counterexample. -/
theorem counterexample_requires_uncappable_layout (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧ ¬ HasCap R := by
  obtain ⟨T,a,b,prime,ha,hm,t,fail,_⟩ := obstruction h
  obtain ⟨R⟩ := t.reciprocal
  refine ⟨T,a,b,R,prime,ha,hm,fail,?_⟩
  intro hc
  have H := bound_of_cap R hc
  rw [insert_erase ha] at H
  exact fail.not_ge H

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.bound_of_cap
#print axioms GilbertPollak.Plane.gilbert_pollak_of_caps
#print axioms GilbertPollak.Plane.caps_of_layouts
#print axioms GilbertPollak.Plane.gilbert_pollak_of_layouts
#print axioms GilbertPollak.Plane.counterexample_requires_uncappable_layout
