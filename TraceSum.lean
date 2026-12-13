import Outline
import LinkStep
import WallTube

/-! The boundary term of a lift follows from local circular links.
Subtracting the test value at q removes any need for a second sign convention. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Finset
open scoped Classical
variable {W : Type} [Fintype W] {D : Type} [MetricSpace D] {A : Atlas D}
  {M : Finset D} {S : Set D}

theorem corner_sum {K : Type} [Fintype K] (start stop : W ≃ K) (f : W → ℤ)
    (p q : K) (first : f (start.symm p) = 0 ∧ f (stop.symm p) = 1)
    (others : ∀ m, m ≠ p → m ≠ q → f (start.symm m) = f (stop.symm m)) (χ : K → ℤ) :
    ∑ w, (χ (start w) - χ (stop w)) * f w = χ q - χ p := by
  let ψ := fun m => χ m - χ q
  calc
    _ = ∑ w, (ψ (start w) * f w - ψ (stop w) * f w) := by
      exact sum_congr rfl fun w _ => by unfold ψ; ring
    _ = ∑ m, (ψ m * f (start.symm m) - ψ m * f (stop.symm m)) := by
      rw [sum_sub_distrib,sum_sub_distrib,← Equiv.sum_comp start.symm,← Equiv.sum_comp stop.symm
        (fun w => ψ (stop w) * f w)]
      simp
    _ = χ q - χ p := by
      rw [sum_eq_single_of_mem p (mem_univ p)]
      · simp [first.1,first.2,ψ]
      intro m _ hp
      by_cases h : m = q
      · simp [ψ,h]
      rw [others m hp h,sub_self]

theorem Atlas.Jump.crossing {p q : D} (J : A.Jump S p q) (wall : A.Wall S p q)
    (o : D) (ho : o ∈ S) :
    ∃ r > 0, ∀ w z, dist w o < r → dist z o < r →
      A.inside w → A.inside z → A.dev w + A.dev z = 2 * A.dev o → A.LeftAt p q w →
      J.value w - J.value z = 1 := by
  obtain ⟨V,_,sub,_,hs⟩ := A.wall_tube wall
  obtain ⟨r,hr,h⟩ := J.left o ho
  obtain ⟨s,hs',h'⟩ := J.right o ho
  refine ⟨min r s,lt_min hr hs',?_⟩
  intro w z hw hz hi hj he hl
  have hrz : A.LeftAt q p z := by
    rw [A.left_flip]
    have h₀ := (hs o (sub ho)).mp ho
    have hh : wedge (A.dev q - A.dev p) (A.dev w - A.dev p) +
        wedge (A.dev q - A.dev p) (A.dev z - A.dev p) =
        2 * wedge (A.dev q - A.dev p) (A.dev o - A.dev p) := by
      rw [show A.dev z = 2 * A.dev o - A.dev w from eq_sub_of_add_eq' he,two_mul (A.dev o)]
      simp only [wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
      ring
    unfold Atlas.LeftAt at hl
    linarith
  rw [h w (lt_min_iff.mp hw).1 hl hi,h' z (lt_min_iff.mp hz).2 hrz hj,sub_zero]

theorem separation_of_jump {p q : ↥M} (wall : A.Wall S p q) (J : A.Jump S p q)
    (start stop : W ≃ ↥M) (side : ∀ w, A.Arc (start w) (stop w))
    (mid : W → D) (hm : ∀ w, mid w ∈ (side w).side)
    (free : ∀ w z, z ∈ (side w).side → z ∉ M)
    (boundary : ∀ m ∈ M, ¬ A.inside m)
    (corners : ∀ m : ↥M, A.Corner m (side (start.symm m)).side (side (stop.symm m)).side) :
    Nonempty (Separation A S p q start stop mid) := by
  have ht (w : W) : ∃ k, J.Trace (side w).side k :=
    J.trace wall (side w)
      (fun z hz e => free w z hz (e.symm ▸ p.property))
      (fun z hz e => free w z hz (e.symm ▸ q.property))
  choose f hf using ht
  refine ⟨⟨J.value,J.stable,J.crossing wall,f,?_,fun w => hf w _ (hm w)⟩⟩
  apply corner_sum start stop f p q
  · exact J.corner_start wall (corners p) (hf _) (hf _)
  · intro m hp hq
    exact J.corner_away wall (corners m) (boundary _ m.property)
      (fun he => hp (Subtype.ext he)) (fun he => hq (Subtype.ext he)) (hf _) (hf _)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.corner_sum
#print axioms GilbertPollak.Plane.separation_of_jump
