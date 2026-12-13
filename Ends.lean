import Crease
import MaxLine

/-!
A straight crease can end only at a boundary mark.

Near an unmarked side point use one half-disk chart, with a linear
functional positive on its inward half. The affine height on the side
and the value at a nearby interior crease point determine an affine
plane. Convexity bounds the height above by that plane in the triangle
between the point and the side. Equality at the midpoint then forces
local affinity, a contradiction.
-/

set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane.Atlas
open Metric Set
open scoped Topology

variable {D : Type*} [MetricSpace D]

/-- A half-disk centered at zero, including its straight side. -/
def halfDisk (N : ℂ →L[ℝ] ℝ) (r : ℝ) : Set ℂ :=
  ball (0 : ℂ) r ∩ {z | 0 ≤ N z}

theorem convex_halfDisk (N : ℂ →L[ℝ] ℝ) (r : ℝ) : Convex ℝ (halfDisk N r) :=
  (convex_ball _ _).inter (convex_halfSpace_ge N.toLinearMap.isLinear 0)

/-- Centered coordinates at one ordinary boundary point. The lift maps
the half-disk isometrically onto an intrinsic ball, with the flat side
corresponding exactly to boundary points in that ball. -/
structure SideChart (A : Atlas D) (a : D) where
  r : ℝ
  pos : 0 < r
  N : ℂ →L[ℝ] ℝ
  nonzero : N ≠ 0
  lift : ℂ → D
  iso : ∀ z ∈ halfDisk N r, ∀ w ∈ halfDisk N r, dist (lift z) (lift w) = dist z w
  dev : ∀ z ∈ halfDisk N r, A.dev (lift z) = A.dev a + z
  inside : ∀ z ∈ halfDisk N r, A.inside (lift z) ↔ 0 < N z
  image : lift '' halfDisk N r = ball a r

/-- At every unmarked boundary point the original data agree with
an affine function on a straight side. No chart is prescribed at a
mark, and different charts can have overlapping developed images. -/
structure StraightSides (A : Atlas D) (g : D → ℝ) (M : Finset D) : Prop where
  continuous : Continuous g
  marks : ∀ a ∈ M, ¬ A.inside a
  side : ∀ a, ¬ A.inside a → a ∉ M →
    ∃ (C : SideChart A a) (B : ℂ →L[ℝ] ℝ),
      ∀ z ∈ halfDisk C.N C.r, C.N z = 0 → g (C.lift z) = g a + B z

variable {A : Atlas D} {a x : D} {g u : D → ℝ}

namespace SideChart
variable (C : SideChart A a)

theorem coordinates {y : D} (hy : y ∈ ball a C.r) :
    A.dev y - A.dev a ∈ halfDisk C.N C.r ∧ C.lift (A.dev y - A.dev a) = y := by
  rw [← C.image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [C.dev _ hz, add_sub_cancel_left]
  exact ⟨hz, rfl⟩

theorem center : C.lift 0 = a := by
  simpa only [sub_self] using (C.coordinates (mem_ball_self C.pos)).2

theorem continuous : ContinuousOn C.lift (halfDisk C.N C.r) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε, hε, ?_⟩
  intro w hw h
  rwa [C.iso _ hw _ hz]

/-- Along a segment from the flat side to an interior point of the
half-disk, continuity supplies the boundary value and every strict
intermediate point is in the open disk. -/
theorem segment_upper (hu : A.ConvexHeight u)
    {w q : ℂ} (hw : w ∈ halfDisk C.N C.r) (hw0 : C.N w = 0)
    (hq : q ∈ halfDisk C.N C.r) (hq0 : 0 < C.N q)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    u (C.lift ((1 - t) • w + t • q)) ≤
      (1 - t) * u (C.lift w) + t * u (C.lift q) := by
  let path (s : ℝ) := (1 - s) • w + s • q
  let f := C.lift ∘ path
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : path s ∈ halfDisk C.N C.r :=
    convex_halfDisk _ _ hw hq (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  have hc : ContinuousOn f (Icc 0 1) := by
    have cp : Continuous path := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    exact C.continuous.comp cp.continuousOn (fun s hs => hp s hs)
  have hh : Rows.ChordConvex (u ∘ f) 0 1 := by
    apply Rows.ChordConvex.of_local_midpoints (hu.1.comp_continuousOn hc)
    intro s hs hs'
    have hsi : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs'.le⟩
    have hi : A.inside (f s) := by
      apply (C.inside _ (hp s hsi)).mpr
      unfold path
      rw [map_add, map_smul, hw0, smul_zero, zero_add, map_smul, smul_eq_mul]
      exact mul_pos hs hq0
    obtain ⟨d, hd, hmid⟩ := hu.2 _ hi
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hc s hsi d hd
    refine ⟨δ, hδ, ?_⟩
    intro e he heδ h1 h2
    have hm : s - e ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have hplus : s + e ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
    have hm' : dist (s - e) s < δ := by
      rwa [Real.dist_eq, show s - e - s = -e by ring, abs_neg, abs_of_pos he]
    have hp' : dist (s + e) s < δ := by
      rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]
    apply hmid _ _ (hclose _ hm hm') (hclose _ hplus hp')
    simp only [f, Function.comp_apply, C.dev _ (hp _ hm), C.dev _ (hp _ hplus),
      C.dev _ (hp _ hsi)]
    simp only [path, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h := hh 0 t 1 le_rfl ht ht' le_rfl
  have h0 : path 0 = w := by simp [path]
  have h1 : path 1 = q := by simp [path]
  simp only [f, Function.comp_apply, h0, h1, sub_zero] at h
  change u (C.lift (path t)) ≤ _
  linarith

end SideChart

/-- The midpoint between a point of the flat side and an interior
point q has a whole neighborhood swept out by segments to q from
nearby points of that same side. -/
private theorem swept_neighborhood (N : ℂ →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    {q : ℂ} (hq : 0 < N q) :
    ∀ᶠ z in 𝓝 ((1 / 2 : ℝ) • q), ∃ (w : ℂ) (t : ℝ),
      w ∈ halfDisk N r ∧ N w = 0 ∧ 0 < t ∧ t < 1 ∧ z = (1 - t) • w + t • q := by
  let mid := (1 / 2 : ℝ) • q
  let t (z : ℂ) := N z / N q
  let w (z : ℂ) := (1 - t z)⁻¹ • (z - t z • q)
  have ht : Continuous t := N.continuous.div_const _
  have ht0 : t mid = 1 / 2 := by
    unfold t mid
    rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hq.ne']
  have hw0 : w mid = 0 := by
    unfold w
    rw [ht0]
    simp [mid]
  have hw : ContinuousAt w mid := by
    have hc : ContinuousAt (fun z => 1 - t z) mid := continuousAt_const.sub ht.continuousAt
    have hn : 1 - t mid ≠ 0 := by rw [ht0]; norm_num
    exact (hc.inv₀ hn).smul (continuousAt_id.sub (ht.continuousAt.smul continuousAt_const))
  have h₁ : ∀ᶠ z in 𝓝 mid, t z ∈ Ioo (0 : ℝ) 1 :=
    ht.continuousAt.tendsto.eventually
      (Filter.eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (by rw [ht0]; constructor <;> norm_num)))
  have h₂ : ∀ᶠ z in 𝓝 mid, w z ∈ ball (0 : ℂ) r :=
    hw.tendsto.eventually (Filter.eventually_mem_set.mpr (isOpen_ball.mem_nhds
      (show w mid ∈ ball (0 : ℂ) r by rw [hw0]; exact mem_ball_self hr)))
  refine (h₁.and h₂).mono ?_
  rintro z ⟨⟨hpos, hlt⟩, hmem⟩
  have hn : N (w z) = 0 := by
    unfold w t
    rw [map_smul, map_sub, map_smul, smul_eq_mul (N z / N q), div_mul_cancel₀ _ hq.ne',
      sub_self, smul_zero]
  refine ⟨w z, t z, ⟨hmem, hn.ge⟩, hn, hpos, hlt, ?_⟩
  unfold w
  rw [smul_inv_smul₀ (sub_pos.mpr hlt).ne', sub_add_cancel]

/-- A continuous locally convex height that touches a local affine
upper bound in the interior is affine near that point. -/
theorem affineAt_of_upper (hu : A.ConvexHeight u) (hx : A.inside x)
    (M : ℂ →L[ℝ] ℝ) (hb : ∀ᶠ y in 𝓝 x, u y ≤ u x + M (A.dev y - A.dev x)) :
    A.AffineAt u x := by
  obtain ⟨r, hr, _, hiso, hsurj⟩ := A.chart x hx
  obtain ⟨d, hd, hmid⟩ := hu.2 x hx
  obtain ⟨ε, hε, hupper⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨M, Metric.eventually_nhds_iff.mpr ⟨min r (min d ε), lt_min hr (lt_min hd hε), ?_⟩⟩
  intro y hy
  obtain ⟨hyr, hy'⟩ := lt_min_iff.mp hy
  obtain ⟨hyd, hyε⟩ := lt_min_iff.mp hy'
  let z := A.dev x + (A.dev x - A.dev y)
  have hdist : dist z (A.dev x) = dist y x := by
    unfold z
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm,
      hiso _ hyr _ (mem_ball_self hr)]
  obtain ⟨w, hw, he⟩ := hsurj z (show z ∈ ball (A.dev x) r by rwa [mem_ball, hdist])
  have hdw : dist w x = dist y x := by
    rw [← hiso _ hw _ (mem_ball_self hr), he, hdist]
  have hsum : A.dev y + A.dev w = 2 * A.dev x := by rw [he]; unfold z; ring
  have h2 := hmid y w hyd (hdw.trans_lt hyd) hsum
  have h3 := hupper (hdw.trans_lt hyε)
  rw [he] at h3
  unfold z at h3
  rw [add_sub_cancel_left, map_sub] at h3
  refine le_antisymm (hupper hyε) ?_
  rw [map_sub]
  linarith

/-- A segment from the midpoint of the flat side to an interior
point cannot have a nonaffine midpoint when its height agrees with
the secant there. -/
theorem SideChart.affine_midpoint (C : SideChart A a) (hu : A.ConvexHeight u)
    (B : ℂ →L[ℝ] ℝ)
    (side : ∀ w ∈ halfDisk C.N C.r, C.N w = 0 → u (C.lift w) = u a + B w)
    {y : D} (hy : y ∈ ball a C.r) (hyi : A.inside y)
    (hx : x ∈ ball a C.r) (hxi : A.inside x)
    (hxdev : A.dev x - A.dev a = (1 / 2 : ℝ) • (A.dev y - A.dev a))
    (hxheight : 2 * u x = u a + u y) : A.AffineAt u x := by
  let q := A.dev y - A.dev a
  obtain ⟨hq, hlift⟩ := C.coordinates hy
  have hn : 0 < C.N q := (C.inside _ hq).mp (by rwa [hlift])
  let k := (u y - u a - B q) / C.N q
  let M := B + k • C.N
  have hqM : M q = u y - u a := by
    change B q + k * C.N q = _
    unfold k
    rw [div_mul_cancel₀ _ hn.ne']
    linarith
  have hxM : u x = u a + M (A.dev x - A.dev a) := by
    rw [hxdev, map_smul, smul_eq_mul, hqM]
    linarith
  have hupp : ∀ᶠ z in 𝓝 ((1 / 2 : ℝ) • q), u (C.lift z) ≤ u a + M z := by
    refine (swept_neighborhood C.N C.pos hn).mono ?_
    rintro z ⟨w, t, hw, hw0, ht, ht', rfl⟩
    have hwM : M w = B w := by
      change B w + k * C.N w = B w
      rw [hw0, mul_zero, add_zero]
    have h := C.segment_upper hu hw hw0 hq hn ht ht'
    rw [side w hw hw0, hlift] at h
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hwM, hqM]
    linarith
  apply affineAt_of_upper hu hxi M
  have ht : Filter.Tendsto (fun z => A.dev z - A.dev a) (𝓝 x) (𝓝 ((1 / 2 : ℝ) • q)) := by
    change Filter.Tendsto _ _ (𝓝 ((1 / 2 : ℝ) • (A.dev y - A.dev a)))
    rw [← hxdev]
    exact (A.continuous.sub continuous_const).continuousAt.tendsto
  refine ((Filter.eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).and
    (ht.eventually hupp)).mono ?_
  rintro z ⟨hz, hub⟩
  rw [(C.coordinates hz).2, map_sub] at hub
  rw [hxM, map_sub, map_sub]
  linarith

variable {v : ℂ} {M : Finset D}

/-- Extend an affine trace to both boundary points by continuity. -/
theorem Line.height_closed (L : A.Line x v) (hu : Continuous u) {b m : ℝ}
    (htrace : ∀ t ∈ Ioo L.lo L.hi, u (L.move t) = b + t * m) :
    ∀ t ∈ Icc L.lo L.hi, u (L.move t) = b + t * m := by
  have hc : ContinuousOn L.move (Icc L.lo L.hi) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro w hw h
    rw [Real.dist_eq] at h
    exact (L.length w hw t ht).trans_lt h
  have he : IsClosed {t ∈ Icc L.lo L.hi | u (L.move t) = b + t * m} :=
    isClosed_Icc.isClosed_eq (hu.comp_continuousOn hc)
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hsub : Ioo L.lo L.hi ⊆ {t ∈ Icc L.lo L.hi | u (L.move t) = b + t * m} :=
    fun t ht => ⟨Ioo_subset_Icc_self ht, htrace t ht⟩
  have hcl := closure_minimal hsub he
  rw [closure_Ioo (L.bounds.1.trans L.bounds.2).ne] at hcl
  exact fun _ ht => (hcl ht).2

/-- At either end, a nearby interior point and the intervening
midpoint lie in the same intrinsic boundary chart. A straight side
there would force the midpoint to be locally affine. -/
theorem Line.marked_point (L : A.Line x v) (h : A.Greatest g u)
    (boundary : A.StraightSides g M) {b m : ℝ}
    (htrace : ∀ t ∈ Ioo L.lo L.hi,
      u (L.move t) = b + t * m ∧ ¬ A.AffineAt u (L.move t))
    {e : ℝ} (he : e ∈ Icc L.lo L.hi) (ha : ¬ A.inside (L.move e)) :
    L.move e ∈ M := by
  by_contra hm
  obtain ⟨C, B, hB⟩ := boundary.side _ ha hm
  have hs : ∀ w ∈ halfDisk C.N C.r, C.N w = 0 →
      u (C.lift w) = u (L.move e) + B w := by
    intro w hw hw0
    have hw' : ¬ A.inside (C.lift w) := by
      rw [C.inside _ hw, hw0]
      exact lt_irrefl _
    rw [h.2.1 _ hw', h.2.1 _ ha, hB _ hw hw0]
  have hcl : e ∈ closure (Ioo L.lo L.hi) := by
    rwa [closure_Ioo (L.bounds.1.trans L.bounds.2).ne]
  obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.mp hcl C.r C.pos
  rw [dist_comm, Real.dist_eq] at hdist
  let s := (e + t) / 2
  have hs' : s ∈ Ioo L.lo L.hi := by
    unfold s
    constructor <;> linarith [he.1, he.2, ht.1, ht.2]
  have hdist' : |s - e| < C.r := by
    rw [abs_lt] at hdist ⊢
    unfold s
    constructor <;> linarith [C.pos, hdist.1, hdist.2]
  have htc : t ∈ Icc L.lo L.hi := Ioo_subset_Icc_self ht
  have hsc : s ∈ Icc L.lo L.hi := Ioo_subset_Icc_self hs'
  have hty : L.move t ∈ ball (L.move e) C.r := (L.length t htc e he).trans_lt hdist
  have hsy : L.move s ∈ ball (L.move e) C.r := (L.length s hsc e he).trans_lt hdist'
  have hdev : A.dev (L.move s) - A.dev (L.move e) =
      (1 / 2 : ℝ) • (A.dev (L.move t) - A.dev (L.move e)) := by
    rw [L.straight _ hsc, L.straight _ he, L.straight _ htc]
    simp only [s, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hheight : 2 * u (L.move s) = u (L.move e) + u (L.move t) := by
    have hclosed := L.height_closed h.1.1 (b := b) (m := m) (fun w hw => (htrace w hw).1)
    rw [hclosed _ hsc, hclosed _ he, hclosed _ htc]
    unfold s
    ring
  exact (htrace s hs').2 (C.affine_midpoint h.1 B hs hty (L.interior _ ht.1 ht.2)
    hsy (L.interior _ hs'.1 hs'.2) hdev hheight)

/-- Every nonaffine interior point lies on an entire straight,
nonaffine open chord with two marked endpoints. -/
theorem marked_crease [CompactSpace D] (A : Atlas D) {g u : D → ℝ}
    (h : A.Greatest g u) (M : Finset D) (boundary : A.StraightSides g M)
    (x : D) (hx : A.inside x) (hne : ¬ A.AffineAt u x) :
    ∃ (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v) (m : ℝ),
      L.move L.lo ∈ M ∧ L.move L.hi ∈ M ∧
      ∀ t ∈ Ioo L.lo L.hi, u (L.move t) = u x + t * m ∧ ¬ A.AffineAt u (L.move t) := by
  obtain ⟨d, hd, m, hall⟩ := A.crease h x hx hne
  obtain ⟨L⟩ := A.line_exists x hx d hd
  have hle := (L.bounds.1.trans L.bounds.2).le
  exact ⟨d, hd, L, m, L.marked_point h boundary (hall L) ⟨le_rfl, hle⟩ L.ends.1,
    L.marked_point h boundary (hall L) ⟨hle, le_rfl⟩ L.ends.2, hall L⟩

/-- Compactness gives a finite fiber over each position avoiding the
finitely many developed marks. Every point of the fiber has an
injective chart, including points on unmarked sides. -/
theorem StraightSides.finite_fiber [CompactSpace D] (boundary : A.StraightSides g M)
    {w : ℂ} (hw : w ∉ A.dev '' (M : Set D)) :
    {z : D | A.dev z = w}.Finite := by
  have hc : IsClosed {z : D | A.dev z = w} := isClosed_eq A.continuous continuous_const
  apply hc.isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have local_injective : ∃ r > 0, ∀ z ∈ ball y r, A.dev z = A.dev y → z = y := by
    by_cases h : A.inside y
    · obtain ⟨r, hr, _, hiso, _⟩ := A.chart _ h
      refine ⟨r, hr, ?_⟩
      intro z hz he
      rw [← dist_eq_zero, ← hiso _ hz _ (mem_ball_self hr), he, dist_self]
    · have hnot : y ∉ M := fun hm => hw ⟨y, hm, hy⟩
      obtain ⟨C, _, _⟩ := boundary.side y h hnot
      refine ⟨C.r, C.pos, ?_⟩
      intro z hz he
      have hh := (C.coordinates hz).2
      rw [he, sub_self, C.center] at hh
      exact hh.symm
  obtain ⟨r, hr, hinj⟩ := local_injective
  refine ⟨ball y r, isOpen_ball, ?_⟩
  ext z
  constructor
  · intro hz
    exact hinj z hz.1 (Eq.trans hz.2 (Eq.symm hy))
  · rintro rfl
    exact ⟨mem_ball_self hr, hy⟩

/-- On any nonconstant developed segment we can choose a test point
with finitely many lifts. This avoids any assumption about the number
of sheets directly above a marked position. -/
theorem StraightSides.finite_fiber_along [CompactSpace D] (boundary : A.StraightSides g M)
    (w : ℂ) (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo (0 : ℝ) r, {z : D | A.dev z = w + t • v}.Finite := by
  let f (t : ℝ) := w + t • v
  have hi : Function.Injective f := by
    intro s t h
    exact smul_left_injective ℝ hv (add_left_cancel h)
  have hf : (f ⁻¹' (A.dev '' (M : Set D))).Finite :=
    (M.finite_toSet.image A.dev).preimage hi.injOn
  by_contra hn
  apply Ioo_infinite hr
  apply hf.subset
  intro t ht
  by_contra htm
  exact hn ⟨t, ht, boundary.finite_fiber htm⟩

end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.SideChart.segment_upper

#print axioms GilbertPollak.Plane.Atlas.affineAt_of_upper

#print axioms GilbertPollak.Plane.Atlas.SideChart.affine_midpoint

#print axioms GilbertPollak.Plane.Atlas.Line.height_closed
#print axioms GilbertPollak.Plane.Atlas.Line.marked_point
#print axioms GilbertPollak.Plane.Atlas.marked_crease

#print axioms GilbertPollak.Plane.Atlas.StraightSides.finite_fiber_along
