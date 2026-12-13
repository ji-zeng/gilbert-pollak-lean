import WallFamily
import WallBanks

/-!
An open straight wall is the full inverse image of its supporting line
in a suitable intrinsic neighborhood. The neighborhood excludes other
sheets of the development above this line. Its radius can shrink toward
either endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set

variable {D : Type} [MetricSpace D] (A : Atlas D) {S : Set D} {p q x : D} {v : ℂ}

theorem wall_linear (h : A.Wall S p q) :
    IsPreconnected S ∧ p ∈ closure S ∧ q ∈ closure S ∧ A.dev p ≠ A.dev q := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  have lt := L.bounds.1.trans L.bounds.2
  have cont : ContinuousOn L.move (Icc L.lo L.hi) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, ?_⟩
    intro t ht hts
    rw [Real.dist_eq] at hts
    exact (L.length t ht s hs).trans_lt hts
  have incl (t : ℝ) (ht : t ∈ Icc L.lo L.hi) :
      L.move t ∈ closure (L.move '' Ioo L.lo L.hi) := by
    apply ((cont t ht).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo lt.ne]
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl, lt.le⟩
  have hr : L.hi ∈ Icc L.lo L.hi := ⟨lt.le, le_rfl⟩
  refine ⟨isPreconnected_Ioo.image _ (cont.mono Ioo_subset_Icc_self), incl _ hl, incl _ hr, ?_⟩
  rw [L.straight _ hl, L.straight _ hr]
  intro he
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  exact lt.ne (smul_left_injective ℝ hne (add_left_cancel he))

/-- In the frame of the line, vanishing of the endpoint determinant
exactly specifies the transverse coordinate. -/
private theorem line_test (L : A.Line x v) (w : ℂ) :
    wedge (A.dev (L.move L.hi) - A.dev (L.move L.lo)) (w - A.dev (L.move L.lo)) = 0 ↔
      wedge v w = wedge v (A.dev x) := by
  have lt := L.bounds.1.trans L.bounds.2
  rw [L.straight L.lo ⟨le_rfl, lt.le⟩, L.straight L.hi ⟨lt.le, le_rfl⟩]
  have he : wedge (A.dev x + L.hi • v - (A.dev x + L.lo • v))
      (w - (A.dev x + L.lo • v)) =
      (L.hi - L.lo) * (wedge v w - wedge v (A.dev x)) := by
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he, mul_eq_zero, or_iff_right (sub_ne_zero.mpr lt.ne'), sub_eq_zero]

/-- An interior wall point has a neighborhood in which a point on the
developed line must lie on the same lift. The longitudinal difference
recovers the change of line parameter. -/
private theorem line_near (L : A.Line x v) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo L.lo L.hi) :
    ∃ r > 0, ∀ y ∈ ball (L.move t) r, wedge v (A.dev y) = wedge v (A.dev x) →
      y ∈ L.move '' Ioo L.lo L.hi := by
  obtain ⟨R, hR, _, hchart, _⟩ := A.chart _ (L.interior t ht.1 ht.2)
  have ht' := Ioo_subset_Icc_self ht
  let r := min R (min (t - L.lo) (L.hi - t))
  have hr : 0 < r := lt_min hR (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  refine ⟨r, hr, ?_⟩
  intro y hy hw
  have hyR : y ∈ ball (L.move t) R := ball_subset_ball (min_le_left _ _) hy
  let s := dot v (A.dev y) - dot v (A.dev x)
  have distance : |s-t| = dist y (L.move t) := by
    apply (sq_eq_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, ← hchart y hyR _ (mem_ball_self hR), sub_dist hv,
      L.straight _ ht', (dot_move _ hv t).1, (dot_move _ hv t).2, hw]
    unfold s
    ring
  have hd : |s-t| < r := distance.trans_lt hy
  obtain ⟨hdR, hδ⟩ := lt_min_iff.mp hd
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  have hs : s ∈ Ioo L.lo L.hi := by
    constructor <;> linarith [(abs_lt.mp h₁).1, (abs_lt.mp h₂).2]
  have hs' := Ioo_subset_Icc_self hs
  have hsR : L.move s ∈ ball (L.move t) R := (L.length _ hs' _ ht').trans_lt hdR
  refine ⟨s, hs, ?_⟩
  apply dist_eq_zero.mp
  rw [← hchart _ hsR _ hyR, L.straight _ hs']
  have he := sub_dist hv (A.dev (L.move s)) (A.dev y)
  rw [L.straight _ hs', (dot_move _ hv s).1, (dot_move _ hv s).2, hw,
    show dot v (A.dev x) + s = dot v (A.dev y) by unfold s; ring] at he
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] using he

theorem wall_tube (h : A.Wall S p q) :
    ∃ V : Set D, IsOpen V ∧ S ⊆ V ∧ V ⊆ {x | A.inside x} ∧
      ∀ z ∈ V, (z ∈ S ↔ wedge (A.dev q - A.dev p) (A.dev z - A.dev p) = 0) := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  let U := {z | wedge v (A.dev z) = wedge v (A.dev x) → z ∈ L.move '' Ioo L.lo L.hi}
  refine ⟨{z | A.inside z} ∩ interior U, A.interior_open.inter isOpen_interior,
    ?_, inter_subset_left, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hnear⟩ := A.line_near L hv ht
    have hsub : ball (L.move t) r ⊆ U := fun y hy => hnear y hy
    exact ⟨L.interior t ht.1 ht.2, interior_maximal hsub isOpen_ball (mem_ball_self hr)⟩
  · intro z hz
    rw [A.line_test L]
    refine ⟨?_, interior_subset hz.2⟩
    rintro ⟨t, ht, rfl⟩
    rw [L.straight _ (Ioo_subset_Icc_self ht)]
    exact (dot_move _ hv t).2

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.wall_linear
#print axioms GilbertPollak.Plane.Atlas.wall_tube
