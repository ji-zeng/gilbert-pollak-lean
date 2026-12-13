import MeshDarts
import Follows
import TreePaths
import TraceEdges

/-!
The walk along the tree in a gap starts in the last slot of the gap
and continues through slots 0 to the length of its inner list.
The trace gives both the simplicity of this walk and the unique gap
containing the reverse of each directed step.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

private theorem inner_get (i : Fin (R.n+1)) (k : ℕ) (hk : k ≤ (G i).C.inner.length) :
    ((G i).C.first :: (G i).C.inner)[k]? = some ((G i).pos k) := by
  have hlt : k < ((G i).C.first :: (G i).C.inner).length := by
    simpa only [List.length_cons] using Nat.lt_succ_iff.mpr hk
  have he := (G i).slots.2.1 k _ (List.getElem?_eq_getElem hlt)
  rw [zero_add] at he
  exact (List.getElem?_eq_getElem hlt).trans (congrArg some he.symm)

private theorem bank_position (hf : G.Follows f) (i : Fin (R.n+1)) (k : ℕ) (hk : G.bankSlot i k) :
    ∃ n, (f i.val)[n]? = some ((G i).pos k) ∧ k = if n = 0 then (G i).last else n-1 := by
  rcases hk with rfl | hle
  · refine ⟨0, ?_, by simp⟩
    rw [hf i]
    exact congrArg some (G i).slots.first.1.symm
  · refine ⟨k+1, ?_, by simp⟩
    rw [hf i]
    exact G.inner_get i k hle

theorem simple_of_trace (T : RootTrace R S f) (hf : G.Follows f) : G.Simple := by
  intro i k m hk hm he
  obtain ⟨u, hu, hu'⟩ := G.bank_position hf i k hk
  obtain ⟨v, hv, hv'⟩ := G.bank_position hf i m hm
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp hv
  have hd := T.nodup i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
  have huv : u = v := hd.getElem_inj_iff.mp (e₁.trans (he.trans e₂.symm))
  rw [huv] at hu'
  exact hu'.trans hv'.symm

private theorem pair_at {L : List ℂ} {c d : ℂ} :
    [c,d] <:+: L ↔ ∃ k, L[k]? = some c ∧ L[k+1]? = some d := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, by simpa using h 0 (by simp), by simpa [Nat.add_comm] using h 1 (by simp)⟩
  · rintro ⟨k, h₁, h₂⟩
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp h₂
    refine ⟨k, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    intro i hi
    have tmp : i = 0 ∨ i = 1 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases tmp with rfl | rfl
    · simpa using h₁
    · simpa [Nat.add_comm] using h₂

theorem step_of_bank (hf : G.Follows f) {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    BankStep f 0 R.n x.1.val (G.site x d) (G.site x (d+1)) := by
  refine ⟨Nat.zero_le _, Nat.le_of_lt_succ x.1.isLt, ?_⟩
  rw [hf x.1, pair_at]
  unfold site
  rcases h with ⟨h₁, h₂⟩ | ⟨hlt, h₂⟩
  · rw [h₁, h₂]
    exact ⟨0, congrArg some (G x.1).slots.first.1.symm,
      congrArg some (G x.1).slots.first.2.symm⟩
  · rw [h₂]
    exact ⟨G.slot x d + 1, G.inner_get _ _ hlt.le, G.inner_get _ _ hlt⟩

private theorem bank_border (i : Fin (R.n+1)) (k m : ℕ)
    (hb : (k = (G i).last ∧ m = 0) ∨ (k < (G i).C.inner.length ∧ m = k+1)) :
    Gap.Border 0 (G i).last k m := by
  rcases hb with h | ⟨h, e⟩
  · exact .inr h
  · exact .inl ⟨Nat.zero_le _, e, by unfold Gap.Plan.last; omega⟩

private theorem realize {i : Fin (R.n+1)} {k m : ℕ} {c d : ℂ}
    (hb : (k = (G i).last ∧ m = 0) ∨ (k < (G i).C.inner.length ∧ m = k+1))
    (hc : (G i).pos k = c) (hd : (G i).pos m = d) :
    ∃ (x : G.Index) (e : Fin 3), x.1.val = i.val ∧ G.bank x e ∧
      G.site x e = c ∧ G.site x (e+1) = d := by
  have hp := G.bank_border i k m hb
  obtain ⟨x, e, hx, h₁, h₂⟩ := G.dart_exists i k m (((G i).incidence.2 _ _).mpr hp).1
  refine ⟨x, e, congrArg Fin.val hx, ?_, ?_, ?_⟩
  · unfold bank
    rw [hx, h₁, h₂]
    exact hb
  · unfold site
    rw [hx, h₁, hc]
  · unfold site
    rw [hx, h₂, hd]

theorem bank_of_step (hf : G.Follows f) {i : ℕ} {c d : ℂ} (h : BankStep f 0 R.n i c d) :
    ∃ (x : G.Index) (e : Fin 3), x.1.val = i ∧ G.bank x e ∧
      G.site x e = c ∧ G.site x (e+1) = d := by
  let j : Fin (R.n+1) := ⟨i, Nat.lt_succ_iff.mpr h.2.1⟩
  have he : [c,d] <:+: f j.val := h.2.2
  rw [hf j, pair_at] at he
  obtain ⟨n, h₁, h₂⟩ := he
  cases n with
  | zero =>
    exact G.realize (i := j) (k := (G j).last) (m := 0) (.inl ⟨rfl, rfl⟩)
       ((G j).slots.first.1.trans (Option.some.inj h₁))
       ((G j).slots.first.2.trans (Option.some.inj h₂))
  | succ n =>
    change ((G j).C.first :: (G j).C.inner)[n]? = some c at h₁
    change ((G j).C.first :: (G j).C.inner)[n+1]? = some d at h₂
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp h₂
    simp only [List.length_cons] at hlen
    refine G.realize (i := j) (k := n) (m := n+1) (.inr ⟨by omega, rfl⟩) ?_ ?_
    · simpa only [zero_add] using (G j).slots.2.1 n c h₁
    · simpa only [zero_add] using (G j).slots.2.1 (n+1) d h₂

theorem pairs_of_trace (T : RootTrace R S f) (hf : G.Follows f) : G.bankPairs := by
  intro x d hb
  have h := G.step_of_bank hf hb
  obtain ⟨j, hj, _⟩ := T.reverse_row h
  obtain ⟨y, e, hy, hb', hy₁, hy₂⟩ := G.bank_of_step hf hj
  have hne : x.1 ≠ y.1 := fun eq => T.reverse_distinct h hj ((congrArg Fin.val eq).trans hy)
  have m : G.Match x y d e := ⟨hy₂.symm, hy₁.symm, .inr ⟨hne, hb, hb'⟩⟩
  refine ⟨y.1, hne.symm, ⟨y, e, rfl, m⟩, ?_⟩
  intro v g hv
  have hb'' : G.bank v g := by
    rcases hv.2.2 with ⟨hi, h₁, h₂⟩ | h'
    · have hh := G.bank_border x.1 (G.slot x d) (G.slot x (d+1)) hb
      have hrev := G.dart v g
      rw [← hi, ← h₂, ← h₁] at hrev
      exact False.elim ((((G x.1).incidence.2 _ _).mpr hh).2 hrev)
    · exact h'.2.2
  have hv' := G.step_of_bank hf hb''
  rw [← hv.1, ← hv.2.1] at hv'
  exact Fin.ext ((T.unique_row hv' hj).trans hy.symm)

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.simple_of_trace
#print axioms GilbertPollak.Plane.Plans.step_of_bank
#print axioms GilbertPollak.Plane.Plans.bank_of_step
#print axioms GilbertPollak.Plane.Plans.pairs_of_trace
