import Incidence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Reconstructing incidence from the integer boundary identity.

An exterior dual leaf and the closing dart of its gap have the same
label. At each pair (mark, label), the integer identity forces the
incoming and outgoing dart counts to agree. Matching these finite
fibers gives a permutation. There is no finiteness assumption on the
ambient types of marks or dual nodes.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Network
open Finset
open scoped Classical

variable {V A I : Type*} {n : ℕ} (G : Network V A I n)

private def label : V ⊕ ℕ → V ⊕ ℕ
  | .inl f => if h : ∃ i, G.exterior f i then .inr (Classical.choose h) else .inl f
  | .inr i => .inr i

private theorem label_gap
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (x : V ⊕ ℕ) (i : ℕ) (hx : G.onGap x i) : G.label x = .inr i := by
  cases x with
  | inl f =>
    have h : ∃ j, G.exterior f j := ⟨i, hx⟩
    simp only [label, dite_eq_left h]
    exact congrArg Sum.inr (unique f _ _ (Classical.choose_spec h) hx)
  | inr j => exact congrArg Sum.inr (show j = i from hx)

private def belongs (x : V ⊕ ℕ) : V ⊕ ℕ → Prop
  | .inl f => x = .inl f
  | .inr j => G.onGap x j

private theorem belongs_label (x : V ⊕ ℕ) : G.belongs x (G.label x) := by
  cases x with
  | inl f =>
    simp only [label]
    split
    · next h => exact Classical.choose_spec h
    · rfl
  | inr i => rfl

private theorem compatible (x y : V ⊕ ℕ) (e : G.label x = G.label y) :
    x = y ∨ ∃ j, G.onGap x j ∧ G.onGap y j := by
  have hx := G.belongs_label x
  have hy := G.belongs_label y
  rw [← e] at hy
  cases h : G.label x with
  | inl f =>
    rw [h] at hx hy
    exact Or.inl (Eq.trans hx (Eq.symm hy))
  | inr j =>
    rw [h] at hx hy
    exact Or.inr ⟨j, hx, hy⟩

private def pairing (χ : A → ℤ) (w : V ⊕ ℕ → ℤ) : ℤ :=
  ∑ d : G.Dart, (χ (G.dartFrom d) - χ (G.dartTo d)) * w (G.dartFace d)

/-- In the sum on all darts, the extra closing dart cancels the
boundary term selected by the potential. -/
private theorem pairing_delta (h : G.Stokes)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (χ : A → ℤ) (k : ℕ) (hk : k ≤ n) (w : V ⊕ ℕ → ℤ)
    (hw : ∀ x j, G.onGap x j → j ≤ n → w x = if k = j then 1 else 0) :
    G.pairing χ w = 0 := by
  have H := h k hk χ (fun f => w (.inl f))
    (fun f j hf => hw (.inl f) j hf (bound f j hf))
  have he : ∑ e : ↥G.edges,
      ((χ (G.source e) - χ (G.target e)) * w (.inl (G.left e)) +
       (χ (G.target e) - χ (G.source e)) * w (.inl (G.right e))) =
      χ (G.original (nextMark n k)) - χ (G.original k) := by
    rw [← H, ← sum_coe_sort (s := G.edges)]
    refine sum_congr rfl ?_
    intro e _
    ring
  unfold pairing
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib]
  simp only [dartFrom, dartTo, dartFace]
  let t : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [he, sum_eq_single_of_mem t (mem_univ t)]
  · rw [hw (.inr t.val) k rfl hk]
    simp only [t, ↓reduceIte]
    ring
  · intro j _ hj
    have hkj : k ≠ j.val := fun e => hj (Fin.ext e.symm)
    rw [hw (.inr j.val) j.val rfl (Nat.le_of_lt_succ j.isLt)]
    simp [hkj]

private def test (v x : V ⊕ ℕ) : ℤ := if G.label x = v then 1 else 0

private theorem test_gap
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (k : ℕ) (x : V ⊕ ℕ) (j : ℕ) (hx : G.onGap x j) :
    G.test (.inr k) x = if k = j then 1 else 0 := by
  simp [test, G.label_gap unique x j hx, eq_comm]

/-- A label away from the boundary can be tested by adding its indicator
to the selector of gap zero and subtracting the unmodified identity. -/
private theorem pairing_test (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (χ : A → ℤ) (v : V ⊕ ℕ) : G.pairing χ (G.test v) = 0 := by
  by_cases hv : ∃ k, k ≤ n ∧ v = .inr k
  · obtain ⟨k, hk, rfl⟩ := hv
    exact G.pairing_delta h bound χ k hk _ (fun x j hx _ => G.test_gap unique k x j hx)
  let z := G.test (.inr 0)
  have hz : G.pairing χ z = 0 :=
    G.pairing_delta h bound χ 0 (Nat.zero_le n) _ (fun x j hx _ => G.test_gap unique 0 x j hx)
  have ht : G.pairing χ (fun x => G.test v x + z x) = 0 := by
    apply G.pairing_delta h bound χ 0 (Nat.zero_le n)
    intro x j hx hj
    have ne : Sum.inr j ≠ v := fun e => hv ⟨j, hj, e.symm⟩
    have zero : G.test v x = 0 := by simp [test, G.label_gap unique x j hx, ne]
    rw [zero, zero_add]
    exact G.test_gap unique 0 x j hx
  have he : G.pairing χ (fun x => G.test v x + z x) =
      G.pairing χ (G.test v) + G.pairing χ z := by
    simp only [pairing, mul_add, sum_add_distrib]
  rwa [he, hz, add_zero] at ht

private def key (mark : G.Dart → A) (d : G.Dart) : A × (V ⊕ ℕ) :=
  (mark d, G.label (G.dartFace d))

private theorem count_key (mark : G.Dart → A) (m : A) (v : V ⊕ ℕ) :
    ∑ d : G.Dart, (if mark d = m then (1 : ℤ) else 0) * G.test v (G.dartFace d) =
      (Fintype.card {d // G.key mark d = (m,v)} : ℤ) := by
  rw [Fintype.card_subtype, natCast_card_filter]
  refine sum_congr rfl ?_
  intro d _
  by_cases hd : mark d = m <;> simp [key, test, hd]

/-- The two indicators count occurrences of a single (mark, label) pair. -/
private theorem equal_fibers (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (z : A × (V ⊕ ℕ)) :
    Fintype.card {d // G.key G.dartTo d = z} =
      Fintype.card {d // G.key G.dartFrom d = z} := by
  rcases z with ⟨m, v⟩
  have H := G.pairing_test h unique bound (fun x => if x = m then 1 else 0) v
  simp only [pairing, sub_mul, sum_sub_distrib] at H
  rw [G.count_key G.dartFrom m v, G.count_key G.dartTo m v] at H
  exact_mod_cast (sub_eq_zero.mp H).symm

/-- If the exterior leaves have unambiguous in-range gap labels, Stokes
provides a combinatorial successor permutation of all darts. -/
theorem incidence_of_stokes (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n) : G.Incidence := by
  let e (z : A × (V ⊕ ℕ)) :
      {d // G.key G.dartTo d = z} ≃ {d // G.key G.dartFrom d = z} :=
    Fintype.equivOfCardEq (G.equal_fibers h unique bound z)
  let σ := Equiv.ofFiberEquiv e
  refine ⟨σ, fun d => ?_⟩
  have he : G.key G.dartTo d = G.key G.dartFrom (σ d) := (Equiv.ofFiberEquiv_map e d).symm
  exact ⟨congrArg Prod.fst he, G.compatible _ _ (congrArg Prod.snd he)⟩

end GilbertPollak.Network

#print axioms GilbertPollak.Network.incidence_of_stokes
