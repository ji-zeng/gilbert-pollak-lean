import Recipe
import Contour

/-! Every nontrivial embedded layout has a finite collection of positively
oriented triangle recipes, one for each bank in contour order. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ}
  (R : Reciprocal a b P l)

private theorem finish_nil {s t : ℂ} (h : Trail S P a s [] t) : s = t := by
  cases h
  rfl

theorem Reciprocal.bank (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) (i : ℕ) (hi : i ≤ R.n) :
    Gap.Bank S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i) := by
  obtain ⟨⟨x,L,left,free,prev⟩,⟨K,right,avoid⟩,middle⟩ := T.routes R.hu
  have nb : b ∉ insert a P := T.no_fork (by
    rw [card_insert_of_notMem T.frame_edge.2.2.1] at many
    omega)
  rcases hi.eq_or_lt with rfl | lt
  · rw [show Network.nextMark R.n R.n = 0 by simp [Network.nextMark], R.root]
    refine ⟨b,K,right,avoid,?_⟩
    rintro rfl
    have eq : b = R.p R.n := finish_nil right
    exact nb (eq.symm ▸ R.site_mem le_rfl)
  rw [show Network.nextMark R.n i = i+1 by simp [Network.nextMark,lt]]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [R.root]
    refine ⟨x,L,left,free,?_⟩
    rintro rfl
    have eq : R.p 1 = b := by simpa using prev
    exact nb (eq ▸ R.site_mem lt)
  exact middle i pos lt

theorem Reciprocal.recipes (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) : Recipes R S := by
  intro i hi
  have hn := R.layout.disk.lt
  have hnext : Network.nextMark R.n i ≤ R.n := by unfold Network.nextMark; split <;> omega
  have ne : R.p (Network.nextMark R.n i) ≠ R.p i := by
    intro he
    have eq := R.sites_distinct T.frame_edge.2.2.1 ⟨Nat.zero_le _,hnext⟩ ⟨Nat.zero_le _,hi⟩ he
    unfold Network.nextMark at eq
    split at eq <;> omega
  exact T.fill_bank (R.site_mem hnext) (R.site_mem hi) ne (R.bank T many i hi)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Reciprocal.bank
#print axioms GilbertPollak.Plane.Reciprocal.recipes
