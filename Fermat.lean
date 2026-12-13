import Plane

/-!
Local geometry of a minimizing junction in the complex plane.
The competitor in open_angle moves two incident branches to a new point
and pays for the additional segment back to the old junction.
-/
set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane

/-- Direction of the segment from a to b, normalized when a and b differ. -/
def ray (a b : ℂ) : ℂ := (b - a) / (↑(dist a b) : ℂ)

theorem ray_norm {a b : ℂ} (h : a ≠ b) : ‖ray a b‖ = 1 := by
  have hd : 0 < dist a b := dist_pos.mpr h
  have he : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [ray, Complex.norm_div, Complex.norm_of_nonneg hd.le, he, div_self hd.ne']

/-- Squared length of one branch after moving along the sum of the two rays. -/
private theorem shifted_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t d : ℝ) :
    ‖(t : ℂ) * (u + v) - (d : ℂ) * u‖^2 = d^2 + t * (t - d) * ‖u + v‖^2 := by
  calc
    _ = d * (d - t) * ‖u‖^2 + t * d * ‖v‖^2 + t * (t - d) * ‖u + v‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = _ := by rw [hu, hv]; ring

/-- Bound the new length by the tangent estimate for the square root.
The error term is explicitly quadratic in the displacement parameter. -/
private theorem shifted_bound {o a v : ℂ} (ha : o ≠ a) (hv : ‖v‖ = 1) (t : ℝ) :
    dist (o + (t : ℂ) * (ray o a + v)) a ≤
      dist o a - t * ‖ray o a + v‖^2 / 2 +
        t^2 * (‖ray o a + v‖^2 / (2 * dist o a)) := by
  have hd : 0 < dist o a := dist_pos.mpr ha
  have hn : (↑(dist o a) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (↑(dist o a) : ℂ) * ray o a = a - o := mul_div_cancel₀ _ hn
  have he : dist (o + (t : ℂ) * (ray o a + v)) a =
      ‖(t : ℂ) * (ray o a + v) - (↑(dist o a) : ℂ) * ray o a‖ := by
    rw [dist_eq_norm, hr]
    congr 1
    ring
  have hs : dist (o + (t : ℂ) * (ray o a + v)) a ^ 2 =
      (dist o a)^2 + t * (t - dist o a) * ‖ray o a + v‖^2 := by
    rw [he, shifted_sq (ray_norm ha) hv]
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [hs, sq_nonneg (dist (o + (t : ℂ) * (ray o a + v)) a - dist o a)]

private theorem small_parameter (p q : ℝ) (h : ∀ t : ℝ, 0 < t → p ≤ t * q) :
    p ≤ 0 := by
  by_contra! hp
  rcases le_or_gt q 0 with hq | hq
  · linarith only [h 1 zero_lt_one, hp, hq]
  · have ht := h ((p / 2) / q) (by positivity)
    rw [div_mul_cancel₀ _ hq.ne'] at ht
    linarith only [hp, ht]

/-- If no such competitor shortens the network, the angle between the
two branches is at least 120 degrees, expressed as a norm inequality. -/
theorem open_angle {o a b : ℂ} (ha : o ≠ a) (hb : o ≠ b)
    (hmin : ∀ x : ℂ, dist o a + dist o b ≤ dist x a + dist x b + dist o x) :
    ‖ray o a + ray o b‖ ≤ 1 := by
  let S := ‖ray o a + ray o b‖
  have h : S^2 - S ≤ 0 := by
    apply small_parameter _ (S^2 / (2 * dist o a) + S^2 / (2 * dist o b))
    intro t ht
    have h₁ := shifted_bound ha (ray_norm hb) t
    have h₂ := shifted_bound hb (ray_norm ha) t
    rw [add_comm (ray o b) (ray o a)] at h₂
    have hm := hmin (o + (t : ℂ) * (ray o a + ray o b))
    have he : dist o (o + (t : ℂ) * (ray o a + ray o b)) = t * S := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.le]
    rw [he] at hm
    apply (mul_le_mul_iff_right₀ ht).mp
    dsimp only [S] at hm ⊢
    linarith only [h₁, h₂, hm]
  change S ≤ 1
  linarith only [h, sq_nonneg (S - 1)]

private theorem sq_pair {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖x‖^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2

/-- A fourth unit direction cannot satisfy all six angle conditions. -/
theorem four_impossible {w x y z : ℂ}
    (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖w+x‖ ≤ 1) (h2 : ‖w+y‖ ≤ 1) (h3 : ‖w+z‖ ≤ 1)
    (h4 : ‖x+y‖ ≤ 1) (h5 : ‖x+z‖ ≤ 1) (h6 : ‖y+z‖ ≤ 1) : False := by
  have hs : ‖w+x+y+z‖^2 + 2 * (‖w‖^2 + ‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
      ‖w+x‖^2 + ‖w+y‖^2 + ‖w+z‖^2 + ‖x+y‖^2 + ‖x+z‖^2 + ‖y+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [hw, hx, hy, hz] at hs
  linarith only [hs, sq_nonneg ‖w+x+y+z‖, sq_pair h1, sq_pair h2, sq_pair h3,
    sq_pair h4, sq_pair h5, sq_pair h6]

/-- Three unit directions satisfying all pairwise angle conditions balance. -/
theorem three_balance {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖x+y‖ ≤ 1) (h2 : ‖x+z‖ ≤ 1) (h3 : ‖y+z‖ ≤ 1) : x+y+z = 0 := by
  have hs : ‖x+y+z‖^2 + (‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
      ‖x+y‖^2 + ‖x+z‖^2 + ‖y+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [hx, hy, hz] at hs
  apply norm_eq_zero.mp
  apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
  linarith only [hs, sq_nonneg ‖x+y+z‖, sq_pair h1, sq_pair h2, sq_pair h3]

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.ray_norm
#print axioms GilbertPollak.Plane.open_angle
#print axioms GilbertPollak.Plane.four_impossible
#print axioms GilbertPollak.Plane.three_balance
