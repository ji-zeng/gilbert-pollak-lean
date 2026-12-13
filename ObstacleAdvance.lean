import Obstacle

/-!
Advancing past a vacant triangle. Points of the next edge sufficiently
close to its start remain on the positive side of the first edge.
The determinant identity then compares the two angles at that start.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

open Metric Set

variable {S : Set ℂ} {a b c d : ℂ}

private theorem area_mix (a b c d : ℂ) (t : ℝ) :
    area a b ((1-t) • c + t • d) = (1-t) * area a b c + t * area a b d := by
  simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- If the outgoing edge crossed to the wrong side of ac, a small
positive step from c would lie in the open triangle abc. -/
private theorem nonnegative_turn (h : Corner S a b c) (k : Corner S b c d)
    (edge : segment ℝ c d ⊆ S)
    (blank : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) : 0 ≤ area a c d := by
  let y (t : ℝ) := (1-t) • c + t • d
  have hc : Continuous y := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have ho : IsOpen {t | 0 < area a b (y t)} :=
    isOpen_lt continuous_const ((area_continuous a b).comp hc)
  have h₀ : 0 < area a b (y 0) := by simpa [y] using h.turn
  obtain ⟨ε, hε, hnear⟩ := Metric.isOpen_iff.mp ho 0 h₀
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hy : y t ∈ S := edge ⟨1-t, t, sub_nonneg.mpr ht₁, ht.le, sub_add_cancel _ _, rfl⟩
  have hab : 0 < area a b (y t) := hnear (show t ∈ ball (0 : ℝ) ε by
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht])
  have hbc : 0 < area b c (y t) := by
    have hz : area b c c = 0 := by unfold area wedge; ring
    rw [show y t = (1-t) • c + t • d from rfl, area_mix, hz, mul_zero, zero_add]
    exact mul_pos ht k.turn
  have hca := blank (y t) hy ⟨hab, hbc⟩
  have hz : area c a c = 0 := by simp [area, wedge]
  rw [show y t = (1-t) • c + t • d from rfl, area_mix, hz, mul_zero, zero_add,
    reverse c a d, mul_neg, neg_nonpos] at hca
  exact nonneg_of_mul_nonneg_right hca ht

/-- Both summands on the right are strictly positive in the new angle. -/
private theorem area_product (a b c d x : ℂ) :
    area a c d * area b c x =
      area a b c * area c d x + area a c x * area b c d := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem angle_inclusion (h : Corner S a b c) (k : Corner S b c d)
    (ht : 0 < area a c d) {x : ℂ} (hx : InAngle a c d x) : InAngle b c d x := by
  have he := add_pos (mul_pos h.turn hx.2) (mul_pos hx.1 k.turn)
  rw [← area_product] at he
  exact ⟨pos_of_mul_pos_right he ht.le, hx.2⟩

/-- Replacing ab, bc by ac produces a new corner, except for a
straight continuation where the original strict turn at c is retained. -/
theorem advance (h : Corner S a b c) (k : Corner S b c d) (clean : Clear S a c)
    (edge : segment ℝ c d ⊆ S)
    (blank : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) :
    Corner S a c d ∨ (area a c d = 0 ∧ 0 < area b c d) := by
  rcases (nonnegative_turn h k edge blank).eq_or_lt with he | ht
  · exact Or.inr ⟨he.symm, k.turn⟩
  · left
    exact ⟨ht, clean, k.bc,
      k.empty.mono (fun _ hx hS ha => hx hS (angle_inclusion h k ht ha))⟩

end GilbertPollak.Plane.Gap

#print axioms GilbertPollak.Plane.Gap.advance
