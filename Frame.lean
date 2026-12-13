import Full
import Mathlib.Tactic.LinearCombination

/-! Rotated triangular-lattice coordinates for edge force vectors. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

def vec (u : ℂ) (x y : ℝ) : ℂ := u * (⟨x - y/2, rho*y⟩ : ℂ)
def dot (p q : ℂ) : ℝ := p.re*q.re + p.im*q.im

theorem vec_sub (u : ℂ) (x y a b : ℝ) :
    vec u x y - vec u a b = vec u (x-a) (y-b) := by
  unfold vec
  rw [← mul_sub]
  congr 1
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im] <;> ring

theorem vec_sq {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    ‖vec u x y‖^2 = x^2+y^2-x*y := by
  rw [vec, norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_apply]
  have h : rho^2 = 3/4 := by
    unfold rho
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  change (x-y/2)*(x-y/2) + rho*y*(rho*y) = _
  linear_combination y^2 * h

def flux (p z : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), dot (p (Network.nextMark n i) - p i) (z i)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.vec_sq
