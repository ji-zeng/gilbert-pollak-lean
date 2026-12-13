import TracePlan
import TraceMeet
import MeshPairs
import MeshFaces
import MeshOrder

/-! The quotient identifies exactly the bank occurrences of each
tree vertex. No additional copy on an exposed arc is identified. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

theorem visit_equal (hs : G.Simple) {i : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit i v) (he : G.seams.pos u = G.seams.pos v) : u = v := by
  obtain ⟨j,k,rfl,hk,h₁⟩ := hu
  obtain ⟨m,n,hm,hn,h₂⟩ := hv
  have em : m = j := Fin.ext hm
  subst m
  rw [G.slot_pos h₁,G.slot_pos h₂] at he
  have eq := hs j k n hk hn he
  subst n
  exact G.slot_agree h₁ h₂

private theorem eq_of_step (hf : G.Follows f) (hs : G.Simple) {i j : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit j v) (he : G.seams.pos u = G.seams.pos v)
    (hne : i ≠ j) {z : ℂ} (e : BankStep f 0 R.n i (G.seams.pos u) z)
    (g : BankStep f 0 R.n j z (G.seams.pos u)) : u = v := by
  obtain ⟨x,d,hx,hb,hs₁,hs₂⟩ := G.bank_of_step hf e
  obtain ⟨y,k,hy,hc,ht₁,ht₂⟩ := G.bank_of_step hf g
  have ne : x.1 ≠ y.1 := fun h => hne (hx.symm.trans ((congrArg Fin.val h).trans hy))
  have m : G.Match x y d k := ⟨hs₁.trans ht₂.symm,hs₂.trans ht₁.symm,.inr ⟨ne,hb,hc⟩⟩
  have hx' : G.Visit i (G.corner x d) := ⟨_,_,hx,(G.bank_slots hb).1,G.at_slot _ _⟩
  have hy' : G.Visit j (G.corner y (k+1)) := ⟨_,_,hy,(G.bank_slots hc).2,G.at_slot _ _⟩
  exact (G.visit_equal hs hu hx' hs₁.symm).trans
    ((G.matched_corner m).trans (G.visit_equal hs hy' hv (ht₂.trans he)))

theorem same_vertex (T : RootTrace R S f) (hf : G.Follows f)
    {i j : ℕ} {u v : G.Point} (hu : G.Visit i u) (hv : G.Visit j v)
    (he : G.seams.pos u = G.seams.pos v) : u = v := by
  have hs := G.simple_of_trace T hf
  by_cases hn : i = j
  · subst j
    exact G.visit_equal hs hu hv he
  have hi := G.gap_finite i u (G.visit_gap hu)
  have hj := G.gap_finite j v (G.visit_gap hv)
  have hv' := G.visit_member hf hv
  rw [← he] at hv'
  obtain ⟨z,h⟩ := T.common_vertex R.hu (Nat.zero_le i) hi (Nat.zero_le j) hj hn
    (G.visit_member hf hu) hv'
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact G.eq_of_step hf hs hu hv he hn h₁ h₂
  · rw [he] at h₁ h₂
    exact (G.eq_of_step hf hs hv hu he.symm (Ne.symm hn) h₂ h₁).symm

theorem regular (T : RootTrace R S f) (hf : G.Follows f) : G.Regular where
  exists_slot := G.exists_slot
  agree := G.slot_agree
  unique := G.slot_unique (G.simple_of_trace T hf)
  separate := G.slot_separate
  across := by
    intro i j k m u v hu hv hk hm he
    exact G.same_vertex T hf (i := i.val) (j := j.val) ⟨i,k,rfl,hk,hu⟩ ⟨j,m,rfl,hm,hv⟩
      ((G.slot_pos hu).trans (he.trans (G.slot_pos hv).symm))

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.same_vertex
#print axioms GilbertPollak.Plane.Plans.regular
