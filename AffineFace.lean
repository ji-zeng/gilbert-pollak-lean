import Crease
import Axes

/-!
An open connected face has a single affine expression in developed
coordinates. The development is used only on one chart at a time,
so no injectivity of the development on the entire face is required.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane.Atlas
open Set
open scoped Topology

variable {D : Type*} [MetricSpace D] {A : Atlas D} {u : D → ℝ}

private theorem affine_germ {x : D} (h : A.AffineAt u x) :
    ∃ (L : ℂ →L[ℝ] ℝ) (c : ℝ), ∀ᶠ y in 𝓝 x, u y = L (A.dev y) + c := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, u x - L (A.dev x), hL.mono ?_⟩
  intro y hy
  rw [hy, map_sub]
  ring

/-- Agreement on an intrinsic neighborhood determines the entire affine
map. For each requested direction, take a small step in the same chart. -/
private theorem germ_unique {x : D} (hx : A.inside x)
    {L M : ℂ →L[ℝ] ℝ} {a b : ℝ}
    (h : ∀ᶠ y in 𝓝 x, L (A.dev y) + a = M (A.dev y) + b) :
    ∀ z : ℂ, L z + a = M z + b := by
  obtain ⟨r, hr, _, hiso, honto⟩ := A.chart x hx
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp h
  have h₀ := h.self_of_nhds
  have hlin (z : ℂ) : L z = M z := by
    let t := min r δ / (‖z‖ + 1)
    have ht : 0 < t := div_pos (lt_min hr hδ) (by positivity)
    have hstep : dist (A.dev x + t • z) (A.dev x) < min r δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc
        t * ‖z‖ < t * (‖z‖ + 1) := by linarith only [ht]
        _ = min r δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨hstep₁, hstep₂⟩ := lt_min_iff.mp hstep
    obtain ⟨y, hy, he⟩ := honto _ (Metric.mem_ball.mpr hstep₁)
    have hy' : dist y x < δ := by
      rw [← hiso y hy x (Metric.mem_ball_self hr), he]
      exact hstep₂
    have hy'' := hnear hy'
    simp only [he, map_add, map_smul, smul_eq_mul] at hy''
    apply mul_left_cancel₀ ht.ne'
    linarith only [hy'', h₀]
  intro z
  linarith only [h₀, hlin (A.dev x), hlin z]

/-- Decompose a linear functional along a unit vector and its quarter-turn. -/
private theorem linear_split {v : ℂ} (hv : ‖v‖ = 1) (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = L v * dot v z + L (Complex.I * v) * wedge v z := by
  have h : z = dot v z • v + wedge v z • (Complex.I * v) := by
    apply Complex.ext <;>
      simp only [dot, wedge, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
    · linear_combination -z.re * norm_id hv
    · linear_combination -z.im * norm_id hv
  have he := congrArg L h
  simp only [map_add, map_smul, smul_eq_mul] at he
  linarith only [he]

/-- The two row directions determine the normalized affine coordinates. -/
private theorem linear_form {v : ℂ} (hv : ‖v‖ = 1) (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = form v (L (vec v 0 (-1))) (L v) z := by
  let e := vec v 0 (-1)
  have hw : wedge v e ≠ 0 := by
    have h := wedge_vec hv 1 0 0 (-1)
    have he : vec v 1 0 = v := by
      have h₁ : (⟨1 - 0/2, rho*0⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
      rw [vec, h₁, mul_one]
    rw [he] at h
    unfold e
    rw [h]
    linarith only [rho_pos]
  have hf : form v (L e) (L v) (Complex.I * v) = L (Complex.I * v) := by
    have h := form_split (u := v) hv (L e) (L v) e
    have he : form v (L e) (L v) e = L e := form_x hv _ _
    rw [he, form_y hv] at h
    apply mul_right_cancel₀ hw
    linarith only [h, linear_split hv L e]
  change L z = form v (L e) (L v) z
  rw [form_split (u := v) hv _ _ z, form_y hv, hf]
  exact linear_split hv L z

/-- Propagate one affine germ throughout the face, then extend the
identity to every point of the intrinsic closure by continuity. -/
theorem affine_face (A : Atlas D) {u : D → ℝ} (hc : Continuous u) {v : ℂ} (hv : ‖v‖ = 1)
    (S : Set D) (ho : IsOpen S) (hp : IsPreconnected S)
    (hi : ∀ x ∈ S, A.inside x) (ha : ∀ x ∈ S, A.AffineAt u x) :
    ∃ a b c : ℝ, ∀ x ∈ closure S, u x = form v a b (A.dev x) + c := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · exact ⟨0, 0, 0, by simp [hS]⟩
  obtain ⟨L, c, hL⟩ := affine_germ (ha x hx)
  let U := {z : D | u z = L (A.dev z) + c}
  have hU : S ⊆ interior U := by
    have hxU : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hL
    refine hp.subset_of_closure_inter_subset isOpen_interior ⟨x, hx, hxU⟩ ?_
    rintro y ⟨hy, hyS⟩
    obtain ⟨M, d, hM⟩ := affine_germ (ha y hyS)
    let W := {z : D | u z = M (A.dev z) + d}
    have hyW : y ∈ interior W := mem_interior_iff_mem_nhds.mpr hM
    obtain ⟨z, ⟨hzS, hzW⟩, hzU⟩ := mem_closure_iff.mp hy
      (S ∩ interior W) (ho.inter isOpen_interior) ⟨hyS, hyW⟩
    have hm : ∀ᶠ t in 𝓝 z, u t = M (A.dev t) + d := mem_interior_iff_mem_nhds.mp hzW
    have hl : ∀ᶠ t in 𝓝 z, u t = L (A.dev t) + c := mem_interior_iff_mem_nhds.mp hzU
    have he : ∀ w, M w + d = L w + c :=
      germ_unique (hi z hzS) ((hm.and hl).mono (fun _ ht => ht.1.symm.trans ht.2))
    exact mem_interior_iff_mem_nhds.mpr (hM.mono (fun t ht => ht.trans (he (A.dev t))))
  have he : EqOn u (fun t => L (A.dev t) + c) S := by
    intro z hz
    change z ∈ U
    exact interior_subset (hU hz)
  have hcl := he.closure hc ((L.continuous.comp A.continuous).add continuous_const)
  refine ⟨L (vec v 0 (-1)), L v, c, ?_⟩
  intro y hy
  exact (hcl hy).trans (congrArg (fun r : ℝ => r + c) (linear_form hv L (A.dev y)))

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.affine_face
