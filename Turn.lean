import Frame
import Fermat

/-!
One step of the reciprocal triangle construction. In the triangular lattice
the two sixty-degree rotations of (x,y) are (y,y-x) and (x-y,x).
Their sum is (x,y), and their determinant is x² + y² - xy.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane
open scoped ComplexConjugate

theorem ray_reverse (a b : ℂ) : ray b a = -ray a b := by
  rw [ray, ray, dist_comm b a, ← neg_div, neg_sub]

private theorem unit_conj {p : ℂ} (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp, one_pow, Complex.ofReal_one]

/-- Two unit complex numbers summing to a unit z have product z². -/
private theorem pair_prod {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hz : ‖z‖ = 1) (h : p + q = z) : p * q = z^2 := by
  calc
    p * q = p * q * (z * conj z) := by rw [unit_conj hz, mul_one]
    _ = z * (q * (p * conj p) + p * (q * conj q)) := by
      rw [← h, map_add]
      ring
    _ = z^2 := by rw [unit_conj hp, unit_conj hq, mul_one, mul_one, add_comm q p, h, sq]

/-- A given unit vector decomposes uniquely into two unit vectors, up to order. -/
private theorem unique_pair {p q r s z : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hz : ‖z‖ = 1)
    (h : p + q = z) (h' : r + s = z) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  have hsum : p + q = r + s := h.trans h'.symm
  have hprod : p * q = r * s := (pair_prod hp hq hz h).trans (pair_prod hr hs hz h').symm
  have he : (r - p) * (r - q) = 0 := by
    calc
      _ = r*r - r*(p+q) + p*q := by ring
      _ = 0 := by rw [hsum, hprod]; ring
  rcases mul_eq_zero.mp he with he | he
  · have hrp := sub_eq_zero.mp he
    rw [hrp] at hsum
    exact Or.inl ⟨hrp, (add_left_cancel hsum).symm⟩
  · have hrq := sub_eq_zero.mp he
    rw [hrq, add_comm p q] at hsum
    exact Or.inr ⟨hrq, (add_left_cancel hsum).symm⟩

/-- Split a prescribed incoming lattice direction at a balanced junction.
The determinant fixes the order of the two new sides, while the two
outgoing branches may be assigned to these sides in either order. -/
theorem reciprocal_split {a b c d u : ℂ} {xi yi xj yj : ℤ}
    (hu : ‖u‖ = 1) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d)
    (balance : ray b a + ray b c + ray b d = 0)
    (base : vec u xi yi - vec u xj yj = ray a b) :
    ∃ xk yk : ℤ, xi*yj - yi*xj < xi*yk - yi*xk + (xk*yj - yk*xj) ∧
      ((vec u xi yi - vec u xk yk = ray b c ∧ vec u xk yk - vec u xj yj = ray b d) ∨
       (vec u xi yi - vec u xk yk = ray b d ∧ vec u xk yk - vec u xj yj = ray b c)) := by
  let xk := xi - yi + yj
  let yk := xi - xj + yj
  have hsq : ‖vec u xi yi - vec u xj yj‖^2 = 1 := by
    rw [base, ray_norm hab, one_pow]
  rw [vec_sub, vec_sq hu] at hsq
  have hleft : ‖vec u xi yi - vec u xk yk‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_sub, vec_sq hu, one_pow, ← hsq]
    simp only [xk, yk, Int.cast_add, Int.cast_sub]
    ring
  have hright : ‖vec u xk yk - vec u xj yj‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_sub, vec_sq hu, one_pow, ← hsq]
    simp only [xk, yk, Int.cast_add, Int.cast_sub]
    ring
  refine ⟨xk, yk, ?_, ?_⟩
  · have hunit : (xi-xj)^2 + (yi-yj)^2 - (xi-xj)*(yi-yj) = 1 := by
      exact_mod_cast hsq
    apply sub_pos.mp
    calc
      (0 : ℤ) < 1 := zero_lt_one
      _ = xi*yk - yi*xk + (xk*yj - yk*xj) - (xi*yj - yi*xj) := by
        rw [← hunit]
        dsimp only [xk, yk]
        ring
  · apply unique_pair (ray_norm hbc) (ray_norm hbd) hleft hright (ray_norm hab)
    · calc
        _ = ray a b + (ray b a + ray b c + ray b d) := by rw [ray_reverse a b]; ring
        _ = _ := by rw [balance, add_zero]
    · rw [sub_add_sub_cancel, base]

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.ray_reverse
#print axioms GilbertPollak.Plane.reciprocal_split
