import Atlas
import Contact
import PhysicalLines

/-!
Straight creases in a possibly overlapping development.

The atlas supplies local inverse branches on ordinary balls. Midpoint
inequalities yield convexity on every closed subdisk of such a chart.
Global maximality then permits the local replacement argument from
Contact. The final result follows a lifted line through overlapping
charts, without assuming its endpoints depend continuously on the line.
-/

set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane.Atlas
open Metric Set
open scoped Topology

variable {D : Type*} [MetricSpace D]

/-- Affinity on a neighborhood in the intrinsic metric. -/
def AffineAt (A : Atlas D) (u : D → ℝ) (x : D) : Prop :=
  ∃ L : ℂ →L[ℝ] ℝ, ∀ᶠ y in 𝓝 x, u y = u x + L (A.dev y - A.dev x)

/-- A single inverse branch, used only inside its chart ball. -/
structure DevChart (A : Atlas D) (x : D) where
  r : ℝ
  pos : 0 < r
  inside : ∀ y ∈ ball x r, A.inside y
  iso : ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (A.dev y) (A.dev z) = dist y z
  lift : ℂ → D
  lift_mem : ∀ z ∈ ball (A.dev x) r, lift z ∈ ball x r
  dev_lift : ∀ z ∈ ball (A.dev x) r, A.dev (lift z) = z

theorem devChart (A : Atlas D) (x : D) (hx : A.inside x) : Nonempty (DevChart A x) := by
  classical
  obtain ⟨r, hr, hin, hiso, hsurj⟩ := A.chart x hx
  have ht (z : ℂ) : ∃ y : D, z ∈ ball (A.dev x) r → y ∈ ball x r ∧ A.dev y = z := by
    by_cases hz : z ∈ ball (A.dev x) r
    · obtain ⟨y, hy, he⟩ := hsurj z hz
      exact ⟨y, fun _ => ⟨hy, he⟩⟩
    · exact ⟨x, fun h => (hz h).elim⟩
  choose e he using ht
  exact ⟨⟨r, hr, hin, hiso, e, fun z hz => (he z hz).1, fun z hz => (he z hz).2⟩⟩

namespace DevChart

variable {A : Atlas D} {x : D} (C : DevChart A x)

theorem dev_mem {y : D} (hy : y ∈ ball x C.r) : A.dev y ∈ ball (A.dev x) C.r := by
  rw [mem_ball, C.iso _ hy _ (mem_ball_self C.pos)]
  exact hy

theorem lift_dev {y : D} (hy : y ∈ ball x C.r) : C.lift (A.dev y) = y := by
  have hz := C.dev_mem hy
  rw [← dist_eq_zero, ← C.iso _ (C.lift_mem _ hz) _ hy, C.dev_lift _ hz, dist_self]

theorem center : C.lift (A.dev x) = x := C.lift_dev (mem_ball_self C.pos)

theorem continuous : ContinuousOn C.lift (ball (A.dev x) C.r) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε, hε, ?_⟩
  intro w hw h
  rwa [← C.iso _ (C.lift_mem _ hw) _ (C.lift_mem _ hz), C.dev_lift _ hw, C.dev_lift _ hz]

theorem open_image {S : Set ℂ} (hs : S ⊆ ball (A.dev x) C.r) (ho : IsOpen S) :
    IsOpen (C.lift '' S) := by
  have he : C.lift '' S = ball x C.r ∩ A.dev ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨C.lift_mem z (hs hz), by rwa [mem_preimage, C.dev_lift z (hs hz)]⟩
    · intro hy
      exact ⟨A.dev y, hy.2, C.lift_dev hy.1⟩
  rw [he]
  exact isOpen_ball.inter (ho.preimage A.continuous)

theorem affine_iff (u : D → ℝ) {y : D} (hy : y ∈ ball x C.r) :
    A.AffineAt u y ↔ Contact.AffineNear (u ∘ C.lift) (A.dev y) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    have hm := isOpen_ball.mem_nhds (C.dev_mem hy)
    have ht := (C.continuous.continuousAt hm).tendsto
    rw [C.lift_dev hy] at ht
    refine ((Filter.eventually_mem_set.mpr hm).and (ht.eventually hL)).mono ?_
    rintro z ⟨hz, he⟩
    rw [C.dev_lift z hz] at he
    simpa only [Function.comp_apply, C.lift_dev hy] using he
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    have hm := isOpen_ball.mem_nhds hy
    refine ((Filter.eventually_mem_set.mpr hm).and
      ((A.continuous.continuousAt (x := y)).tendsto.eventually hL)).mono ?_
    rintro z ⟨hz, he⟩
    simpa only [Function.comp_apply, C.lift_dev hz, C.lift_dev hy] using he

/-- Apply the local midpoint criterion along one developed segment.
Each point of the segment stays on this inverse branch. -/
theorem convex_pullback {u : D → ℝ} (hu : A.ConvexHeight u)
    {B : Set ℂ} (hb : B ⊆ ball (A.dev x) C.r) (hcv : Convex ℝ B) :
    ConvexOn ℝ B (u ∘ C.lift) := by
  refine ⟨hcv, ?_⟩
  intro a ha b hb' k l hk hl hkl
  let path (t : ℝ) := (1 - t) • a + t • b
  let f := C.lift ∘ path
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ ball (A.dev x) C.r :=
    hb (hcv ha hb' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
  have hc : ContinuousOn f (Icc 0 1) := by
    have cp : Continuous path := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    exact C.continuous.comp cp.continuousOn (fun t ht => hpath t ht)
  have hc' : Rows.ChordConvex (u ∘ f) 0 1 := by
    apply Rows.ChordConvex.of_local_midpoints (hu.1.comp_continuousOn hc)
    intro t htl htr
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨htl.le, htr.le⟩
    obtain ⟨d, hd, hmid⟩ := hu.2 (f t) (C.inside _ (C.lift_mem _ (hpath t ht)))
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hc t ht d hd
    refine ⟨δ, hδ, ?_⟩
    intro e he heδ h1 h2
    have hm : t - e ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have hp : t + e ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
    have hm' : dist (t - e) t < δ := by
      rwa [Real.dist_eq, show t - e - t = -e by ring, abs_neg, abs_of_pos he]
    have hp' : dist (t + e) t < δ := by
      rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]
    apply hmid _ _ (hclose _ hm hm') (hclose _ hp hp')
    change A.dev (C.lift (path (t - e))) + A.dev (C.lift (path (t + e))) =
      2 * A.dev (C.lift (path t))
    rw [C.dev_lift _ (hpath _ hm), C.dev_lift _ (hpath _ hp), C.dev_lift _ (hpath _ ht)]
    simp only [path, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rcases hk.eq_or_lt with h | hk'
  · have hl' : l = 1 := by linarith
    simp [← h, hl']
  rcases hl.eq_or_lt with h | hl'
  · have hk' : k = 1 := by linarith
    simp [← h, hk']
  have h := hc' 0 l 1 le_rfl hl' (by linarith) le_rfl
  have h0 : path 0 = a := by simp [path]
  have h1 : path 1 = b := by simp [path]
  have h2 : path l = k • a + l • b := by unfold path; rw [show 1 - l = k by linarith]
  simp only [f, Function.comp_apply, h0, h1, h2, sub_zero, show 1 - l = k by linarith] at h
  simp only [Function.comp_apply, smul_eq_mul]
  linarith [congrArg (fun t : ℝ => t * u (C.lift (k • a + l • b))) hkl]

end DevChart
variable {A : Atlas D} {x : D} {g u : D → ℝ}

/-- Midpoint convexity in the atlas is exactly local convexity
expressed in developed coordinates, for a continuous height. -/
theorem convexHeight_iff_germs :
    A.ConvexHeight u ↔ Continuous u ∧ ∀ x, A.inside x → Contact.ConvexGerm A.dev u x := by
  constructor
  · intro hu
    refine ⟨hu.1, ?_⟩
    intro x hx
    obtain ⟨C⟩ := A.devChart x hx
    refine ⟨ball (A.dev x) C.r, u ∘ C.lift, ball_mem_nhds _ C.pos,
      C.convex_pullback hu (Subset.refl _) (convex_ball _ _), ?_⟩
    refine (Filter.eventually_mem_set.mpr (ball_mem_nhds x C.pos)).mono ?_
    intro z hz
    simp only [Function.comp_apply, C.lift_dev hz]
  · rintro ⟨hc, hg⟩
    refine ⟨hc, ?_⟩
    intro x hx
    obtain ⟨V, v, hV, hcv, he⟩ := hg x hx
    have hnear : ∀ᶠ y in 𝓝 x, A.dev y ∈ V ∧ u y = v (A.dev y) :=
      ((A.continuous.continuousAt (x := x)).tendsto.eventually
        (Filter.eventually_mem_set.mpr hV)).and he
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
    refine ⟨δ, hδ, ?_⟩
    intro y z hy hz hmid
    obtain ⟨hyV, hy'⟩ := hδ' hy
    obtain ⟨hzV, hz'⟩ := hδ' hz
    have hval : (1 / 2 : ℝ) • A.dev y + (1 / 2 : ℝ) • A.dev z = A.dev x := by
      rw [← smul_add, hmid, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    have h := hcv.2 hyV hzV (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    rw [hval, smul_eq_mul, smul_eq_mul] at h
    rw [(hδ' (show dist x x < δ by rwa [dist_self])).2, hy', hz']
    linarith

theorem Greatest.toContactEnvelope (h : A.Greatest g u) :
    Contact.Envelope {x | A.inside x} A.dev u where
  continuous := h.1.1
  convex := (convexHeight_iff_germs.mp h.1).2
  greatest := by
    intro W hc hg hb
    refine h.2.2 W (convexHeight_iff_germs.mpr ⟨hc, hg⟩) ?_
    intro z hz
    exact (hb (show z ∈ {x | A.inside x}ᶜ from hz)).trans (h.2.1 z hz)

/-- Local maximality on an arbitrary closed subdisk follows from the
atlas-level greatest-function property. -/
theorem DevChart.maximal (C : DevChart A x) (h : A.Greatest g u)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c r ⊆ ball (A.dev x) C.r) :
    Contact.MaximalAtCenter (u ∘ C.lift) c r := by
  refine h.toContactEnvelope.maximal A.continuous C.lift hr (C.continuous.mono hs)
    (fun z hz => C.dev_lift z (hs hz)) ?_
    (C.open_image (ball_subset_closedBall.trans hs) isOpen_ball)
  rintro _ ⟨z, hz, rfl⟩
  exact C.inside _ (C.lift_mem _ (hs hz))

variable {v : ℂ}

/-- For each interior parameter along a line, choose the chart radius
small enough to stay on the same lift and inside its parameter range. -/
theorem Line.contactChart (L : A.Line x v) (hv : ‖v‖ = 1) (h : A.Greatest g u)
    {t : ℝ} (ht : t ∈ Ioo L.lo L.hi) :
    Nonempty (Contact.LineChart (u ∘ L.move) (fun s => ¬ A.AffineAt u (L.move s)) t) := by
  obtain ⟨C⟩ := A.devChart (L.move t) (L.interior t ht.1 ht.2)
  let r := min (C.r / 2) (min (t - L.lo) (L.hi - t))
  have hr : 0 < r := lt_min (half_pos C.pos) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hsmall : r < C.r := (min_le_left _ _).trans_lt (half_lt_self C.pos)
  have hs : closedBall (A.dev (L.move t)) r ⊆ ball (A.dev (L.move t)) C.r :=
    closedBall_subset_ball hsmall
  have ht' : t ∈ Icc L.lo L.hi := Ioo_subset_Icc_self ht
  have near (s : ℝ) (hst : |s - t| < r) :
      L.move s ∈ ball (L.move t) C.r ∧
        A.dev (L.move s) = A.dev (L.move t) + (s - t) • v := by
    have sb := (lt_min_iff.mp (lt_min_iff.mp hst).2)
    have hs' : s ∈ Icc L.lo L.hi := by
      constructor <;> linarith [(abs_lt.mp sb.1).1, (abs_lt.mp sb.2).2]
    refine ⟨(L.length s hs' t ht').trans_lt (hst.trans hsmall), ?_⟩
    rw [L.straight _ hs', L.straight _ ht', sub_smul, add_assoc, add_sub_cancel]
  refine ⟨⟨u ∘ C.lift, A.dev (L.move t), v, hv, r, hr,
    C.convex_pullback h.1 hs (convex_closedBall _ _),
    h.1.1.comp_continuousOn (C.continuous.mono hs),
    fun _ _ hr' hsub => C.maximal h hr' (hsub.trans hs), ?_, ?_⟩⟩
  · intro s hst
    obtain ⟨hm, he⟩ := near s hst
    simp only [Function.comp_apply, ← he, C.lift_dev hm]
  · intro s hst
    obtain ⟨hm, he⟩ := near s hst
    rw [← he]
    exact not_congr (C.affine_iff u hm)

/-- An affine, nonaffine-in-the-plane trace on any small two-sided
interval continues along the whole lifted line. -/
theorem Line.propagate (L : A.Line x v) (hv : ‖v‖ = 1) (h : A.Greatest g u)
    {b m : ℝ} (start : ∃ t ∈ Ioo L.lo L.hi,
      ∀ᶠ s in 𝓝 t, u (L.move s) = b + s * m ∧ ¬ A.AffineAt u (L.move s)) :
    ∀ t ∈ Ioo L.lo L.hi, u (L.move t) = b + t * m ∧ ¬ A.AffineAt u (L.move t) :=
  Contact.propagate (f := u ∘ L.move) (P := fun s => ¬ A.AffineAt u (L.move s))
    isPreconnected_Ioo (fun _ ht => L.contactChart hv h ht) start

private theorem in_diameter {r t : ℝ} (c v : ℂ) (ht : |t| ≤ r) :
    c + t • v ∈ segment ℝ (c - r • v) (c + r • v) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ :=
    Icc_subset_segment (show t ∈ Icc (-r) r from abs_le.mp ht)
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [sub_eq_add_neg, ← neg_smul, smul_add, smul_add, add_add_add_comm, ← add_smul,
      hab, one_smul, smul_smul, smul_smul, ← add_smul]
  rw [smul_eq_mul, smul_eq_mul] at he
  rw [he]

/-- Every nonaffine interior point of the greatest height lies on a
straight crease in some unit direction v. The height is affine along
the entire open line, while every point of that line remains nonaffine
in the two-dimensional disk. -/
theorem crease (A : Atlas D) {g u : D → ℝ} (h : A.Greatest g u)
    (x : D) (hx : A.inside x) (hne : ¬ A.AffineAt u x) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ m : ℝ, ∀ L : A.Line x v, ∀ t ∈ Ioo L.lo L.hi,
      u (L.move t) = u x + t * m ∧ ¬ A.AffineAt u (L.move t) := by
  obtain ⟨C⟩ := A.devChart x hx
  let r := C.r / 2
  have hr : 0 < r := half_pos C.pos
  have hr' : r < C.r := half_lt_self C.pos
  have hs : closedBall (A.dev x) r ⊆ ball (A.dev x) C.r := closedBall_subset_ball hr'
  have hna := mt (C.affine_iff u (mem_ball_self C.pos)).mpr hne
  obtain ⟨q, M, hqr, _, _, hseg⟩ := Contact.nonaffine_diameter hr (C.maximal h hr hs)
    (C.convex_pullback h.1 hs (convex_closedBall _ _))
    (h.1.1.comp_continuousOn (C.continuous.mono hs)) hna
  let v := r⁻¹ • q
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hqr, inv_mul_cancel₀ hr.ne']
  have hvq : r • v = q := smul_inv_smul₀ hr.ne' q
  refine ⟨v, hv, M v, ?_⟩
  intro L
  refine L.propagate hv h ⟨0, L.bounds, ?_⟩
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo L.lo L.hi ∧ t ∈ ball (0 : ℝ) r :=
    (Filter.eventually_mem_set.mpr (isOpen_Ioo.mem_nhds L.bounds)).and
      (Filter.eventually_mem_set.mpr (ball_mem_nhds _ hr))
  refine near.mono ?_
  rintro t ⟨ht, ht'⟩
  have htt : t ∈ Icc L.lo L.hi := Ioo_subset_Icc_self ht
  have htr : |t| < r := by simpa [mem_ball, Real.dist_eq] using ht'
  have hm : L.move t ∈ ball x C.r := by
    have hlen := L.length t htt 0 (Ioo_subset_Icc_self L.bounds)
    rw [L.origin, sub_zero] at hlen
    exact hlen.trans_lt (htr.trans hr')
  have hz := in_diameter (A.dev x) v htr.le
  rw [hvq] at hz
  obtain ⟨he, hn⟩ := hseg _ hz
  have hi : A.dev x + t • v ∈ ball (A.dev x) r := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
  have hno := hn hi
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, ← L.straight t htt] at he
  rw [← L.straight t htt] at hno
  exact ⟨by simpa only [Function.comp_apply, C.lift_dev hm, C.center] using he,
    mt (C.affine_iff u hm).mp hno⟩

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.DevChart.convex_pullback

#print axioms GilbertPollak.Plane.Atlas.Greatest.toContactEnvelope
#print axioms GilbertPollak.Plane.Atlas.DevChart.maximal

#print axioms GilbertPollak.Plane.Atlas.Line.propagate

#print axioms GilbertPollak.Plane.Atlas.crease
