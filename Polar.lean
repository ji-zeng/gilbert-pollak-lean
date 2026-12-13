import LinkChart

/-!
A polar sector only uses the topology of its source. Its development can
wrap around the center more than once. We pass to metric links and radial
extensions once straight lifted rays are known to realize distance.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric Filter
open scoped Topology

/-- Local rays between two boundary banks. The angular arcs are simple in
the source, but only locally positively oriented in the development. -/
structure Polar {D : Type} [TopologicalSpace D] (p : D → ℂ) (inside : D → Prop)
    (x : D) (F G : Set D) where
  r : ℝ
  pos : 0 < r
  u : ℝ → ℂ
  unit : ∀ t ∈ Ioo (0 : ℝ) 1, ‖u t‖ = 1
  f : ℝ → ℝ → D
  center : ∀ t ∈ Icc (0 : ℝ) 1, f 0 t = x
  dev : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc (0 : ℝ) 1, p (f s t) = p x + s • u t
  ray : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => f s t) (Icc 0 r)
  arc : ∀ s ∈ Ioc 0 r, ContinuousOn (f s) (Icc 0 1)
  simple : ∀ s ∈ Ioc 0 r, InjOn (f s) (Icc 0 1)
  first : ∀ s ∈ Ioc 0 r, f s 0 ∈ F
  last : ∀ s ∈ Ioc 0 r, f s 1 ∈ G
  inward : ∀ s ∈ Ioc 0 r, ∀ t ∈ Ioo (0 : ℝ) 1, inside (f s t)
  orientation : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 t, w ∈ Ioo (0 : ℝ) 1 →
    (t < w → 0 < wedge (u t) (u w)) ∧ (w < t → wedge (u t) (u w) < 0)
  covers : ∀ᶠ y in 𝓝 x, inside y → ∃ s ∈ Ioc 0 r, ∃ t ∈ Ioo (0 : ℝ) 1, f s t = y

namespace Polar
variable {D : Type} [MetricSpace D] (A : Atlas D) {x : D} {F G : Set D}
  (C : Polar A.dev A.inside x F G)
  (hray : ∀ (r : ℝ), 0 < r → ∀ f : ℝ → D, ContinuousOn f (Icc 0 r) →
    ∀ v : ℂ, ‖v‖ = 1 → (∀ t ∈ Icc 0 r, A.dev (f t) = A.dev (f 0) + t • v) →
      dist (f r) (f 0) = r)

private theorem developed_length {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    dist (A.dev (C.f s t)) (A.dev x) = s := by
  rw [C.dev _ ⟨hs.1.le, hs.2⟩ _ (Ioo_subset_Icc_self ht), dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, C.unit _ ht, mul_one, abs_of_pos hs.1]

private theorem arc_wedge {s t w : ℝ} (hs : s ∈ Ioc 0 C.r)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    wedge (A.dev (C.f s t) - A.dev x) (A.dev (C.f s w) - A.dev x) =
      s ^ 2 * wedge (C.u t) (C.u w) := by
  rw [C.dev _ ⟨hs.1.le, hs.2⟩ _ (Ioo_subset_Icc_self ht),
    C.dev _ ⟨hs.1.le, hs.2⟩ _ (Ioo_subset_Icc_self hw),
    add_sub_cancel_left, add_sub_cancel_left]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

include hray in
private theorem ray_length {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    dist (C.f s t) x = s := by
  have ht' := Ioo_subset_Icc_self ht
  have hc := (C.ray t ht').mono (show Icc 0 s ⊆ Icc 0 C.r from
    fun _ hu => ⟨hu.1, hu.2.trans hs.2⟩)
  have h := hray s hs.1 (fun w => C.f w t) hc (C.u t) (C.unit t ht) (by
    intro w hw
    rw [C.center t ht', C.dev w ⟨hw.1, hw.2.trans hs.2⟩ t ht'])
  simpa only [C.center t ht'] using h

include C hray in
theorem corner : A.Corner x F G := by
  intro R hR
  obtain ⟨d, hd, hcov⟩ := Metric.eventually_nhds_iff.mp C.covers
  let r := min R (min C.r d) / 2
  have hpos := lt_min hR (lt_min C.pos hd)
  have hr : 0 < r := half_pos hpos
  obtain ⟨hR', h'⟩ := lt_min_iff.mp (half_lt_self hpos)
  obtain ⟨hr', hd'⟩ := lt_min_iff.mp h'
  have hrs : r ∈ Ioc 0 C.r := ⟨hr, hr'.le⟩
  refine ⟨⟨r, hr, hR', C.f r, C.arc _ hrs, (C.simple _ hrs).mono Ioo_subset_Icc_self,
    C.first _ hrs, C.last _ hrs, C.inward _ hrs, fun _ ht => (ray_length A C hray hrs ht).le,
    fun _ ht => developed_length A C hrs ht, ?_, ?_⟩⟩
  · intro y hi hy hdist
    obtain ⟨s, hs, t, ht, rfl⟩ := hcov (hy.trans_lt hd') hi
    have e := (developed_length A C hs ht).symm.trans hdist
    exact ⟨t, ht, by rw [← e]⟩
  · intro t ht
    obtain ⟨δ, hδ, hor⟩ := Metric.eventually_nhds_iff.mp (C.orientation t ht)
    refine ⟨δ, hδ, ?_⟩
    intro w hw hwt
    obtain ⟨hp, hn⟩ := hor hwt hw
    constructor
    · intro lt
      unfold Atlas.LeftAt
      rw [arc_wedge A C hrs ht hw]
      exact mul_pos (sq_pos_of_pos hr) (hp lt)
    · intro lt
      rw [A.left_flip x (C.f r t), arc_wedge A C hrs ht hw]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (hn lt)

include C hray in
theorem radial :
    ∃ r > 0, ∀ y, A.inside y → dist y x < r →
      ∃ (f : ℝ → D) (v : ℂ), f 0 = x ∧ f (dist y x) = y ∧
        ContinuousOn f (Icc 0 r) ∧ (∀ t ∈ Ioo 0 r, A.inside (f t)) ∧
        (∀ t ∈ Icc 0 r, A.dev (f t) = A.dev x + t • v) := by
  obtain ⟨d, hd, hcov⟩ := Metric.eventually_nhds_iff.mp C.covers
  refine ⟨min C.r d, lt_min C.pos hd, ?_⟩
  intro y hi hy
  obtain ⟨s, hs, t, ht, rfl⟩ := hcov (lt_min_iff.mp hy).2 hi
  have ht' := Ioo_subset_Icc_self ht
  have hsub : Icc 0 (min C.r d) ⊆ Icc 0 C.r :=
    fun _ h => ⟨h.1, h.2.trans (min_le_left _ _)⟩
  refine ⟨fun w => C.f w t, C.u t, C.center _ ht', ?_, (C.ray _ ht').mono hsub, ?_, ?_⟩
  · rw [ray_length A C hray hs ht]
  · intro w hw
    exact C.inward w ⟨hw.1, hw.2.le.trans (min_le_left _ _)⟩ t ht
  · intro w hw
    exact C.dev w (hsub hw) t ht'

end Polar
end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Polar.corner
#print axioms GilbertPollak.Plane.Polar.radial
