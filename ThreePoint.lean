import Mathlib.Analysis.Complex.Basic
import CommonShift

/-!
The three-terminal inequality in the Euclidean plane. Complex multiplication
by a suitable sixth root of unity constructs an equilateral triangle on one
of the two shorter sides. The choice of sign works also for degenerate input.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane
open scoped ComplexConjugate

private theorem cosine (x y : ℂ) :
    ‖x - y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * (x * conj y).re := by
  simp only [Complex.sq_norm, Complex.normSq_sub]

/-- The shorter sides have an included angle of at least sixty degrees,
expressed using a dot product to avoid division by either length. -/
private theorem shorter_sides (x y : ℂ) (hx : ‖x‖ ≤ ‖x - y‖) (hy : ‖y‖ ≤ ‖x - y‖) :
    2 * (x * conj y).re ≤ ‖x * conj y‖ := by
  have hx2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hy2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  rw [cosine] at hx2 hy2
  rw [norm_mul, Complex.norm_conj]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · linarith only [hy2, mul_le_mul_of_nonneg_left h (norm_nonneg x)]
  · linarith only [hx2, mul_le_mul_of_nonneg_left h (norm_nonneg y)]

private theorem cross_bound (w : ℂ) (h : 2 * w.re ≤ ‖w‖) :
    ‖w‖ + w.re ≤ Real.sqrt 3 * |w.im| := by
  have hnon : 0 ≤ ‖w‖ + w.re := by
    linarith only [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs,
    ← Complex.sq_norm_sub_sq_re]
  linarith only [mul_nonneg hnon (sub_nonneg.mpr h)]

/-- Choose the sign of the sixty-degree rotation using the oriented area. -/
private theorem choose_rotation (w : ℂ) (h : 2 * w.re ≤ ‖w‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖1 - r‖ = 1 ∧ 2 * (w * conj r).re ≤ -‖w‖ := by
  let t := if w.im ≤ 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)
  have ht : t^2 = 3/4 := by
    unfold t
    split <;> simp only [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      <;> norm_num
  have hs : 2 * w.im * t = -Real.sqrt 3 * |w.im| := by
    unfold t
    split
    · next him => rw [abs_of_nonpos him]; ring
    · next him => rw [abs_of_nonneg (le_of_not_ge him)]; ring
  let r : ℂ := ⟨1/2, t⟩
  have hr : ‖r‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg r) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (1/2 : ℝ) * (1/2) + t*t = 1^2
    linarith only [ht]
  have hc : 1 - r = conj r := by
    apply Complex.ext
    · change (1 : ℝ) - 1/2 = 1/2
      norm_num
    · change (0 : ℝ) - t = -t
      ring
  refine ⟨r, hr, by rw [hc, Complex.norm_conj, hr], ?_⟩
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  dsimp only [r]
  linarith only [hs, cross_bound w h]

private theorem equilateral_bound (x y : ℂ) (hx : ‖x‖ ≤ ‖x - y‖)
    (hy : ‖y‖ ≤ ‖x - y‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖1 - r‖ = 1 ∧
      (Real.sqrt 3 / 2) * (‖x‖ + ‖y‖) ≤ ‖x - r*y‖ := by
  obtain ⟨r, hr, hr', hd⟩ := choose_rotation (x * conj y) (shorter_sides x y hx hy)
  rw [norm_mul, Complex.norm_conj] at hd
  have he : x * conj (r*y) = (x * conj y) * conj r := by
    rw [map_mul]
    ring
  have hy' : ‖r*y‖ = ‖y‖ := by rw [norm_mul, hr, one_mul]
  refine ⟨r, hr, hr', ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cosine, he, hy', mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hd, sq_nonneg (‖x‖ - ‖y‖)]

private theorem rotation_triangle (a b c o r : ℂ) (hr : ‖r‖ = 1) (hr' : ‖1 - r‖ = 1) :
    ‖(b-a) - r*(c-a)‖ ≤ dist o a + dist o b + dist o c := by
  have he : (b-a) - r*(c-a) = (1-r)*(o-a) + (b-o) + r*(o-c) := by ring
  rw [he]
  calc
    _ ≤ ‖(1-r)*(o-a) + (b-o)‖ + ‖r*(o-c)‖ := norm_add_le _ _
    _ ≤ ‖(1-r)*(o-a)‖ + ‖b-o‖ + ‖r*(o-c)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      rw [dist_comm o b]
      simp only [dist_eq_norm, norm_mul, hr, hr', one_mul]

/-- When bc is a longest side, the two edges through a form a shortest
spanning tree. Compare its length with the three segments to any point o. -/
theorem three_point (a b c o : ℂ) (hab : dist a b ≤ dist b c)
    (hac : dist a c ≤ dist b c) :
    (Real.sqrt 3 / 2) * (dist a b + dist a c) ≤ dist o a + dist o b + dist o c := by
  have hb : dist a b = ‖b-a‖ := by rw [dist_comm, dist_eq_norm]
  have hc : dist a c = ‖c-a‖ := by rw [dist_comm, dist_eq_norm]
  have hbc : dist b c = ‖(b-a) - (c-a)‖ := by
    rw [dist_eq_norm, show b-a-(c-a) = b-c by ring]
  rw [hb, hbc] at hab
  rw [hc, hbc] at hac
  obtain ⟨r, hr, hr', h⟩ := equilateral_bound (b-a) (c-a) hab hac
  rw [hb, hc]
  exact h.trans (rotation_triangle a b c o r hr hr')

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.three_point
