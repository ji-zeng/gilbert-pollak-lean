import Obstacle

/-! Pivoting one bank of a corner to a highest obstacle. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S : Set ℂ} {a b c z : ℂ}

private theorem step_area_product (a b c z x : ℂ) :
    area a b x * area b c z =
      area a b z * area b c x + area a b c * area z b x := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem step_area_mix (a b z w : ℂ) {t s : ℝ} (e : t + s = 1) :
    area a b (t • z + s • w) = t * area a b z + s * area a b w := by
  rw [show s = 1 - t by linarith]
  simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem area_above {p q x : ℂ} {r : ℝ} (h : r < area p q x) :
    ∀ᶠ y in 𝓝 x, r < area p q y :=
  Tendsto.eventually_lt tendsto_const_nhds (area_continuous p q).continuousAt h

/-- Every point of the open replacement bank is in the old angle
and strictly higher than the obstacle, so it has a neighborhood free of S. -/
private theorem pivot_clear (hz : InAngle a b c z)
    (high : ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) : Clear S z b := by
  intro x hx
  obtain ⟨t, s, ht, hs, e, rfl⟩ := hx
  have ha : 0 < area a b (t • z + s • b) := by
    rw [step_area_mix _ _ _ _ e, show area a b b = 0 by unfold area wedge; ring, mul_zero, add_zero]
    exact mul_pos ht hz.1
  have hb : 0 < area b c (t • z + s • b) := by
    rw [step_area_mix _ _ _ _ e, show area b c b = 0 by simp [area, wedge], mul_zero, add_zero]
    exact mul_pos ht hz.2
  have hc : area c a z < area c a (t • z + s • b) := by
    have h : area c a z < area c a b := by
      rw [cycle c a b]
      linarith [split a b c z, hz.1, hz.2]
    rw [step_area_mix _ _ _ _ e]
    linarith [mul_lt_mul_of_pos_left h hs, congrArg (fun r : ℝ => r * area c a z) e]
  filter_upwards [area_above ha, area_above hb, area_above hc] with y h₁ h₂ h₃
  intro hy
  exact (h₃.not_ge (high y hy ⟨h₁, h₂⟩)).elim

/-- Pivot from a to z inside the closed half-plane on the b side of ca. -/
theorem pivot (h : Corner S a b c) (hz : InAngle a b c z) (hn : 0 ≤ area c a z)
    (high : ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) :
    Corner S z b c ∧ ∀ x, InAngle z b c x → InAngle a b c x := by
  have turn : 0 < area a b c := by linarith only [hn, split a b c z, hz.1, hz.2]
  have sub (x : ℂ) (hx : InAngle z b c x) : InAngle a b c x := by
    refine ⟨?_, hx.2⟩
    apply pos_of_mul_pos_left _ hz.2.le
    rw [step_area_product]
    exact add_pos (mul_pos hz.1 hx.2) (mul_pos turn hx.1)
  refine ⟨⟨?_, pivot_clear hz high, h.bc, ?_⟩, sub⟩
  · rw [cycle z b c]
    exact hz.2
  · exact Eventually.mono h.empty fun x hx hs hi => hx hs (sub x hi)

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.pivot
