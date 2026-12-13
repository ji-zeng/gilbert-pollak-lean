import Atlas
import Frame
import PhysicalLines
import Reciprocal

/-! The two test directions and the affine coordinates of physical slopes. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

def wedge (v z : ℂ) : ℝ := v.re*z.im - v.im*z.re

/-- Linear part of the affine piece with dual potential in lattice
coordinates (x,y). Heights have been divided by the inradius rho. -/
def form (u : ℂ) (x y : ℝ) (z : ℂ) : ℝ := -wedge (vec u x y) z / rho

theorem norm_id {v : ℂ} (h : ‖v‖ = 1) : v.re*v.re + v.im*v.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, h, one_pow]

theorem rho_sq : rho^2 = 3/4 := by
  unfold rho
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem wedge_vec {u : ℂ} (hu : ‖u‖ = 1) (x y a b : ℝ) :
    wedge (vec u x y) (vec u a b) = rho * (x * b - y * a) := by
  simp only [wedge, vec, Complex.mul_re, Complex.mul_im]
  linear_combination rho * (x * b - y * a) * norm_id hu

theorem form_split {v u : ℂ} (hv : ‖v‖ = 1) (x y : ℝ) (z : ℂ) :
    form u x y z = form u x y v * dot v z + form u x y (Complex.I * v) * wedge v z := by
  unfold form
  simp only [wedge,dot,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  have h := rho_pos.ne'
  field_simp
  linear_combination ((vec u x y).re*z.im - (vec u x y).im*z.re) * norm_id hv

theorem form_x {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    form u x y (vec u 0 (-1)) = x := by
  rw [form,wedge_vec hu]
  have h := rho_pos.ne'
  field_simp
  ring

theorem form_y {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    form u x y u = y := by
  have he : vec u 1 0 = u := by
    have e : (⟨1 - 0/2, rho*0⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
    rw [vec,e,mul_one]
  nth_rw 2 [← he]
  rw [form,wedge_vec hu]
  have h := rho_pos.ne'
  field_simp
  ring

theorem sub_dist {v : ℂ} (hv : ‖v‖ = 1) (p q : ℂ) :
    dist p q ^ 2 = (dot v p - dot v q)^2 + (wedge v p - wedge v q)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,dot,wedge]
  linear_combination - ((p.re-q.re)^2 + (p.im-q.im)^2) * norm_id hv

theorem form_add (u : ℂ) (x y : ℝ) (z w : ℂ) :
    form u x y (z+w) = form u x y z + form u x y w := by
  simp only [form,wedge,Complex.add_re,Complex.add_im]
  ring

theorem dot_move (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) (t : ℝ) :
    dot v (z + t • v) = dot v z + t ∧ wedge v (z + t • v) = wedge v z := by
  simp only [dot, wedge, Complex.add_re,Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor
  · linear_combination t * norm_id hv
  · ring

theorem frame_midpoint {v : ℂ} (hv : ‖v‖ = 1) (x y z : ℂ)
    (h : dot v y + dot v z = 2 * dot v x)
    (k : wedge v y + wedge v z = 2 * wedge v x) : y+z = 2*x := by
  have he := norm_id hv
  unfold wedge at k
  unfold dot at h
  rw [two_mul]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im]
  · linear_combination v.re * h - v.im * k - (y.re+z.re-2*x.re)*he
  · linear_combination v.im * h + v.re * k - (y.im+z.im-2*x.im)*he

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

theorem Layout.edge_unit {u : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    {i j : ℕ} {E : Edges} (T : Layout u p X Y i j E a b P l) :
    ∀ k m, E k m → ‖vec u (X k) (Y k) - vec u (X m) (Y m)‖ = 1 := by
  induction T with
  | tip h _ he =>
    rintro k m ⟨rfl,rfl⟩
    rw [he,ray_norm h]
  | fork h he _ _ _ _ _ ih ir =>
    intro k m e
    rcases e with e|e|⟨rfl,rfl⟩
    · exact ih k m e
    · exact ir k m e
    · rw [he,ray_norm h]

theorem Reciprocal.steps (R : Reciprocal a b P l) (i j : ℕ) (e : R.E i j) :
    |R.X i - R.X j| ≤ 1 ∧ |R.Y i - R.Y j| ≤ 1 := by
  have h := R.layout.edge_unit i j e
  rw [vec_sub] at h
  have he := vec_sq R.hu ((R.X i : ℝ) - R.X j) ((R.Y i : ℝ)-R.Y j)
  rw [h,one_pow] at he
  have H (x y : ℝ) (h : 1 = x^2 + y^2 - x*y) : |x| < 2 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (x-2*y)]
  have hx : |R.X i - R.X j| < 2 := by exact_mod_cast H _ _ he
  have hy : |R.Y i - R.Y j| < 2 := by
    have H' := H ((R.Y i : ℝ)-R.Y j) ((R.X i : ℝ)-R.X j) (by linarith)
    exact_mod_cast H'
  omega

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.form_split
#print axioms GilbertPollak.Plane.Reciprocal.steps
