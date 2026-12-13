import Axes

/-!
The signed jump across a straight side. Heights use the affine forms
in Axes, so the potential jump is tangent to the side after rotating
the gradient back to the force coordinates.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane

private theorem scale_form (u : ℂ) (x y : ℝ) (z : ℂ) :
    rho * form u x y z = -wedge (vec u x y) z := by
  rw [form, mul_div_cancel₀ _ rho_pos.ne']

/-- Subtract the common value at p to eliminate both affine constants. -/
private theorem relative_height {u p : ℂ} {x y a b c d : ℝ}
    (eqp : form u x y p + c = form u a b p + d) (z : ℂ) :
    wedge (vec u x y - vec u a b) (z-p) =
      rho * (form u a b z + d - (form u x y z + c)) := by
  calc
    _ = rho * ((form u a b z + d - (form u x y z + c)) -
        (form u a b p + d - (form u x y p + c))) := by
      simp only [mul_sub, mul_add, scale_form]
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by rw [eqp, sub_self, sub_zero]

/-- Determine the coefficient of a vector parallel to t using a single
transverse test vector z. No division by a coordinate of t is needed. -/
private theorem parallel_factor {v t z : ℂ} (h : wedge v t = 0)
    (hz : 0 < wedge t z) :
    v = (↑(wedge v z / wedge t z) : ℂ) * t := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hz.ne']
    unfold wedge at h ⊢
    linear_combination -z.re * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hz.ne']
    unfold wedge at h ⊢
    linear_combination -z.im * h

/-- Endpoint agreement makes the potential difference parallel to the
edge. A test point strictly to its left fixes the sign of the coefficient. -/
theorem normal_jump {u p q : ℂ} {x y a b c d : ℝ}
    (eqp : form u x y p + c = form u a b p + d)
    (eqq : form u x y q + c = form u a b q + d)
    (left : ∃ w, 0 < wedge (q-p) (w-p) ∧ form u a b w + d ≤ form u x y w + c) :
    ∃ k : ℝ, 0 ≤ k ∧ vec u x y - vec u a b = (k : ℂ) * (p-q) := by
  obtain ⟨w, hw, hle⟩ := left
  have hq : wedge (vec u x y - vec u a b) (q-p) = 0 := by
    rw [relative_height eqp, eqq, sub_self, mul_zero]
  have ht : wedge (vec u x y - vec u a b) (w-p) ≤ 0 := by
    rw [relative_height eqp]
    exact mul_nonpos_of_nonneg_of_nonpos rho_pos.le (sub_nonpos.mpr hle)
  refine ⟨-(wedge (vec u x y - vec u a b) (w-p) / wedge (q-p) (w-p)),
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht hw.le), ?_⟩
  rw [← neg_sub q p, Complex.ofReal_neg, neg_mul_neg]
  exact parallel_factor hq hw

/-- For an interior edge choose two opposite points in a sufficiently
small chart. Local midpoint convexity gives the test on the left side. -/
theorem interior_test {D : Type*} [MetricSpace D] {A : Atlas D} {g : D → ℝ}
    (hg : A.ConvexHeight g) {u p q : ℂ} {x y a b c d : ℝ}
    (o : D) (ho : A.inside o) (he : g o = form u a b (A.dev o) + d)
    (around : ∀ r : ℝ, 0 < r → ∃ l k : D,
      dist l o < r ∧ dist k o < r ∧ A.dev l + A.dev k = 2 * A.dev o ∧
      0 < wedge (q-p) (A.dev l-p) ∧ g l = form u x y (A.dev l) + c ∧
      g k = form u a b (A.dev k) + d) :
    ∃ w, 0 < wedge (q-p) (w-p) ∧ form u a b w + d ≤ form u x y w + c := by
  obtain ⟨r, hr, hmid⟩ := hg.2 o ho
  obtain ⟨l, k, hl, hk, hs, hw, hgl, hgk⟩ := around r hr
  refine ⟨A.dev l, hw, ?_⟩
  have hm := hmid l k hl hk hs
  rw [he, hgl, hgk] at hm
  have hf : form u a b (A.dev l) + form u a b (A.dev k) =
      2 * form u a b (A.dev o) := by
    rw [← form_add, hs, two_mul, form_add, two_mul]
  linarith only [hm, hf]

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.normal_jump
#print axioms GilbertPollak.Plane.interior_test
