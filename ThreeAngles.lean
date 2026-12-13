import Fan

/-!
The three closed sectors of a balanced fork cover the plane.
Their open interiors are disjoint, and the two edges of each sector
give the corresponding weak half-plane inequalities for the unit rays.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

private theorem wedge_ray (x y z : ℂ) :
    wedge (ray x y) (z-x) = (dist x y)⁻¹ * area x y z := by
  rw [ray, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
  simp only [area, wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem area_ray {x y z : ℂ} (h : 0 ≤ area x y z) :
    0 ≤ wedge (ray x y) (z-x) := by
  rw [wedge_ray]
  exact mul_nonneg (inv_nonneg.mpr dist_nonneg) h

theorem area_ray_rev {x y z : ℂ} (h : 0 ≤ area x y z) :
    wedge (ray y x) (z-y) ≤ 0 := by
  rw [wedge_ray, reverse y x z]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr dist_nonneg) (neg_nonpos.mpr h)

theorem triangle_halves {a b c z : ℂ} (h : ClosedAngle c b a z) :
    wedge (ray a b) (z-a) ≤ 0 ∧ wedge (ray b c) (z-b) ≤ 0 :=
  ⟨area_ray_rev h.2, area_ray_rev h.1⟩

theorem disjoint_angles {a b c d z : ℂ} (h : InAngle c b a z) (g : InAngle d b c z) :
    False := by
  have hc := h.1
  rw [reverse c b z, neg_pos] at hc
  exact (not_lt_of_ge g.2.le) hc

private theorem angle_of_signs {x y b z : ℂ} (hx : x ≠ b) (hy : y ≠ b)
    (u : wedge (ray b x) (z-b) ≤ 0) (v : 0 ≤ wedge (ray b y) (z-b)) :
    ClosedAngle x b y z := by
  rw [wedge_ray] at u v
  rw [ClosedAngle, reverse x b z, neg_nonneg]
  exact ⟨nonpos_of_mul_nonpos_right u (inv_pos.mpr (dist_pos.mpr hx.symm)),
    nonneg_of_mul_nonneg_right v (inv_pos.mpr (dist_pos.mpr hy.symm))⟩

/-- The signed transverse components sum to zero. Somewhere around
the cycle a nonnegative component is followed by a nonpositive one. -/
theorem three_angles {a b c d : ℂ} (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b)
    (bal : ray b a + ray b c + ray b d = 0) :
    ∀ z, ClosedAngle c b a z ∨ ClosedAngle d b c z ∨ ClosedAngle a b d z := by
  intro z
  have sum : wedge (ray b a) (z-b) + wedge (ray b c) (z-b) + wedge (ray b d) (z-b) = 0 := by
    calc
      _ = wedge (ray b a + ray b c + ray b d) (z-b) := by
        simp only [wedge, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by rw [bal]; simp [wedge]
  rcases le_total 0 (wedge (ray b a) (z-b)) with u | u
  · rcases le_total (wedge (ray b c) (z-b)) 0 with v | v
    · exact Or.inl (angle_of_signs hc ha v u)
    · exact Or.inr (Or.inl (angle_of_signs hd hc (by linarith only [sum, u, v]) v))
  · rcases le_total 0 (wedge (ray b d) (z-b)) with w | w
    · exact Or.inr (Or.inr (angle_of_signs ha hd u w))
    · exact Or.inr (Or.inl (angle_of_signs hd hc w (by linarith only [sum, u, w])))

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.area_ray
#print axioms GilbertPollak.Plane.Gap.area_ray_rev
#print axioms GilbertPollak.Plane.Gap.triangle_halves
#print axioms GilbertPollak.Plane.Gap.disjoint_angles
#print axioms GilbertPollak.Plane.Gap.three_angles
