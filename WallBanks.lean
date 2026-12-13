import Wall
import Crease

/-!
The two local sides of a lifted straight chord. All neighborhoods,
components and closures are intrinsic to the disk. Overlapping developed
images have no effect on the selection of a component along each bank.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas

open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)
    {U S : Set D} {p q x : D}

private def sideValue (a b w : ℂ) : ℝ := wedge (b-a) (w-a)

private theorem side_reverse (a b w : ℂ) : sideValue b a w = -sideValue a b w := by
  simp only [sideValue, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem side_normal (a b w : ℂ) (t : ℝ) :
    sideValue a b (w + t • (Complex.I * (b-a))) = sideValue a b w + t * ‖b-a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sideValue, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem side_convex (a b : ℂ) : Convex ℝ {w | 0 < sideValue a b w} := by
  intro u hu v hv s t hs ht hst
  change 0 < sideValue a b u at hu
  change 0 < sideValue a b v at hv
  change 0 < sideValue a b (s • u + t • v)
  have he : sideValue a b (s • u + t • v) = s * sideValue a b u + t * sideValue a b v := by
    simp only [sideValue, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination ((b.re-a.re)*a.im - (b.im-a.im)*a.re) * hst
  rw [he]
  rcases hs.eq_or_lt with h | h
  · have ht' : 0 < t := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs hu.le) (mul_pos ht' hv)
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg ht hv.le)

/-- Connectedness and incidence of the open chord, independently of
the number of times the whole disk covers a point of the plane. -/
private theorem wall_data (h : A.Wall S p q) :
    IsPreconnected S ∧ S.Nonempty ∧ p ∈ closure S ∧ q ∈ closure S ∧ A.dev p ≠ A.dev q ∧
    ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0 := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  have hlt : L.lo < L.hi := L.bounds.1.trans L.bounds.2
  have hc : ContinuousOn L.move (Icc L.lo L.hi) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht r hr
    refine ⟨r, hr, ?_⟩
    intro s hs hst
    rw [Real.dist_eq] at hst
    exact (L.length s hs t ht).trans_lt hst
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl, hlt.le⟩
  have hr : L.hi ∈ Icc L.lo L.hi := ⟨hlt.le, le_rfl⟩
  have hend (t : ℝ) (ht : t ∈ Icc L.lo L.hi) :
      L.move t ∈ closure (L.move '' Ioo L.lo L.hi) := by
    apply ((hc t ht).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo hlt.ne]
  refine ⟨isPreconnected_Ioo.image _ (hc.mono Ioo_subset_Icc_self),
    ⟨L.move 0, 0, L.bounds, rfl⟩, hend _ hl, hend _ hr, ?_, ?_⟩
  · apply dist_pos.mp
    rw [L.straight _ hl, L.straight _ hr, dist_eq_norm, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  · rintro _ ⟨t, ht, rfl⟩
    rw [L.straight _ hl, L.straight _ hr, L.straight _ (Ioo_subset_Icc_self ht)]
    simp only [sideValue, wedge, add_sub_add_left_eq_sub, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- At every interior point on the developed line, arbitrarily close
opposite points exist in the same chart. Their midpoint is exact. -/
private theorem opposite (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0) (r : ℝ) (hr : 0 < r) :
    ∃ w z, dist w x < r ∧ dist z x < r ∧ A.dev w + A.dev z = 2 * A.dev x ∧
      A.LeftAt p q w ∧ A.LeftAt q p z := by
  obtain ⟨R, hR, _, hchart, hsurj⟩ := A.chart x hx
  let n := Complex.I * (A.dev q - A.dev p)
  have hnorm : 0 < ‖A.dev q - A.dev p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hn : 0 < ‖n‖ := by simpa [n] using hnorm
  let d := min r R / 2
  have hd : 0 < d := half_pos (lt_min hr hR)
  have hdr : d < r := (half_lt_self (lt_min hr hR)).trans_le (min_le_left _ _)
  have hdR : d < R := (half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _)
  let t := d / ‖n‖
  have ht : 0 < t := div_pos hd hn
  have he (s : ℝ) (hs : |s| = t) : dist (A.dev x + s • n) (A.dev x) = d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    exact div_mul_cancel₀ _ hn.ne'
  have lift (s : ℝ) (hs : |s| = t) :
      ∃ y, dist y x < r ∧ A.dev y = A.dev x + s • n := by
    obtain ⟨y, hy, hy'⟩ := hsurj _ ((he s hs).trans_lt hdR)
    refine ⟨y, ?_, hy'⟩
    rwa [← hchart _ hy _ (mem_ball_self hR), hy', he s hs]
  obtain ⟨w, hw, hw'⟩ := lift t (abs_of_pos ht)
  obtain ⟨z, hz', hz''⟩ := lift (-t) (by rw [abs_neg, abs_of_pos ht])
  refine ⟨w, z, hw, hz', ?_, ?_, ?_⟩
  · rw [hw', hz'', neg_smul, two_mul]
    abel
  · change 0 < sideValue (A.dev p) (A.dev q) (A.dev w)
    rw [hw', side_normal, hz, zero_add]
    exact mul_pos ht (sq_pos_of_pos hnorm)
  · change 0 < sideValue (A.dev q) (A.dev p) (A.dev z)
    rw [side_reverse, hz'', side_normal, hz, zero_add, neg_mul, neg_neg]
    exact mul_pos ht (sq_pos_of_pos hnorm)

private def halfBall (p q x : D) (r : ℝ) : Set D :=
  {y | dist y x < r ∧ A.LeftAt p q y}

/-- Lift the convex open half-ball using a single inverse branch. -/
private theorem half_connected (C : A.DevChart x) (p q : D) {r : ℝ} (hr : r ≤ C.r) :
    IsPreconnected (A.halfBall p q x r) := by
  let T := ball (A.dev x) r ∩ {w | 0 < sideValue (A.dev p) (A.dev q) w}
  have hcv : Convex ℝ T := (convex_ball _ _).inter (side_convex _ _)
  have hsub : T ⊆ ball (A.dev x) C.r := fun _ h => ball_subset_ball hr h.1
  have he : A.halfBall p q x r = C.lift '' T := by
    ext y
    constructor
    · rintro ⟨hy, h⟩
      have hy' : y ∈ ball x C.r := hy.trans_le hr
      have hd : A.dev y ∈ ball (A.dev x) r := by
        rwa [mem_ball, C.iso _ hy' _ (mem_ball_self C.pos)]
      exact ⟨A.dev y, ⟨hd, h⟩, C.lift_dev hy'⟩
    · rintro ⟨w, hw, rfl⟩
      have h := hsub hw
      constructor
      · rw [← C.iso _ (C.lift_mem _ h) _ (mem_ball_self C.pos), C.dev_lift _ h]
        exact hw.1
      · change 0 < sideValue (A.dev p) (A.dev q) (A.dev (C.lift w))
        rw [C.dev_lift _ h]
        exact hw.2
  rw [he]
  exact hcv.isPreconnected.image C.lift (C.continuous.mono hsub)

/-- The indicated region occupies this side of a neighborhood of x. -/
private def occupies (p q : D) (B : Region U) (x : D) : Prop :=
  ∃ r > 0, A.halfBall p q x r ⊆ B.pts

private theorem local_bank (hx : A.inside x) (hxS : x ∈ S) (hne : A.dev p ≠ A.dev q)
    (hz : ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0)
    (ha : A.Around U S) : ∃ B : Region U, A.occupies p q B x := by
  obtain ⟨C⟩ := A.devChart x hx
  obtain ⟨d, hd, hnear⟩ := Metric.isOpen_iff.mp isOpen_interior x (ha.2.2.2 hxS)
  let r := min d C.r
  have hr : 0 < r := lt_min hd C.pos
  have hsub : A.halfBall p q x r ⊆ U := by
    rintro y ⟨hy, h⟩
    have hu : y ∈ U ∪ S := interior_subset (hnear (hy.trans_le (min_le_left _ _)))
    apply hu.resolve_right
    intro hyS
    exact h.ne (hz y hyS).symm
  obtain ⟨w, _, hw, _, _, hL, _⟩ := A.opposite hx hne (hz _ hxS) r hr
  have hw' : w ∈ A.halfBall p q x r := ⟨hw, hL⟩
  have hc := A.half_connected C p q (show r ≤ C.r from min_le_right _ _)
  exact ⟨Region.atPoint (hsub hw'), r, hr, hc.subset_connectedComponentIn hw' hsub⟩

private theorem unique_bank {B F : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0)
    (hB : A.occupies p q B x) (hF : A.occupies p q F x) : B = F := by
  obtain ⟨a, ha, h₁⟩ := hB
  obtain ⟨b, hb, h₂⟩ := hF
  obtain ⟨w, _, hw, _, _, hw', _⟩ := A.opposite hx hne hz (min a b) (lt_min ha hb)
  obtain ⟨hwa, hwb⟩ := lt_min_iff.mp hw
  have h₃ : w ∈ B.pts := h₁ ⟨hwa, hw'⟩
  have h₄ : w ∈ F.pts := h₂ ⟨hwb, hw'⟩
  have hu := B.subset h₃
  exact (Region.eq_of_mem h₃ hu).symm.trans (Region.eq_of_mem h₄ hu)

private theorem shrink {B : Region U} {r : ℝ}
    (h : A.halfBall p q x r ⊆ B.pts) {y : D} (hy : dist y x < r) :
    A.occupies p q B y := by
  refine ⟨r - dist y x, sub_pos.mpr hy, ?_⟩
  rintro z ⟨hz, hL⟩
  exact h ⟨by linarith [dist_triangle z y x], hL⟩

/-- A fixed side selects the same connected component all along the
wall. Nearby centers inherit a smaller half-ball in the same component. -/
private theorem along_wall (hc : IsPreconnected S) (hneS : S.Nonempty)
    (hi : S ⊆ {x | A.inside x}) (hne : A.dev p ≠ A.dev q)
    (hz : ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0)
    (ha : A.Around U S) : ∃ B : Region U, A.NearSide S p q B.pts := by
  obtain ⟨o, ho⟩ := hneS
  obtain ⟨B, hB⟩ := A.local_bank (hi ho) ho hne hz ha
  refine ⟨B, ?_⟩
  intro y hy
  have h : A.occupies p q B o ↔ A.occupies p q B y := by
    refine hc.induction₂ (fun a b => A.occupies p q B a ↔ A.occupies p q B b) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ho hy
    intro z hzs
    obtain ⟨F, hF⟩ := A.local_bank (hi hzs) hzs hne hz ha
    obtain ⟨r, hr, hnear⟩ := hF
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r, hr, ?_⟩
    intro w hw
    have h₁ : A.occupies p q F z := ⟨r, hr, hnear⟩
    have h₂ : A.occupies p q F w := A.shrink hnear hw.1
    constructor
    · intro h'
      have he := A.unique_bank (hi hzs) hne (hz _ hzs) h' h₁
      rwa [he]
    · intro h'
      have he := A.unique_bank (hi hw.2) hne (hz _ hw.2) h' h₂
      rwa [he]
  obtain ⟨r, hr, hsub⟩ := h.mp hB
  exact ⟨r, hr, fun _ hw hL => hsub ⟨hw, hL⟩⟩

private theorem attends {B : Region U} (h : A.NearSide S p q B.pts)
    (hx : x ∈ S) : A.occupies p q B x := by
  obtain ⟨r, hr, hside⟩ := h x hx
  exact ⟨r, hr, fun _ hw => hside _ hw.1 hw.2⟩

private theorem bank_closure {B : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0)
    (h : A.occupies p q B x) : x ∈ closure B.pts := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hsub⟩ := h
  obtain ⟨w, _, hw, _, _, hL, _⟩ := A.opposite hx hne hz (min ε r) (lt_min hε hr)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hw
  exact ⟨w, hsub ⟨h₂, hL⟩, by rwa [dist_comm]⟩

/-- The two closures fill a neighborhood of each wall point. Points
on the supporting line can be approached normally inside the chart,
without identifying the supporting line with its projection. -/
private theorem together {B F : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hB : A.occupies p q B x) (hF : A.occupies q p F x) :
    x ∈ interior (closure B.pts ∪ closure F.pts) := by
  obtain ⟨r, hr, hin, _, _⟩ := A.chart x hx
  obtain ⟨a, ha, h₁⟩ := hB
  obtain ⟨b, hb, h₂⟩ := hF
  let d := min r (min a b)
  have hd : 0 < d := lt_min hr (lt_min ha hb)
  have hsub : ball x d ⊆ closure B.pts ∪ closure F.pts := by
    intro w hw
    obtain ⟨hwr, h'⟩ := lt_min_iff.mp (show dist w x < d from hw)
    obtain ⟨hwa, hwb⟩ := lt_min_iff.mp h'
    rcases lt_trichotomy 0 (sideValue (A.dev p) (A.dev q) (A.dev w)) with h | h | h
    · exact Or.inl (subset_closure (h₁ ⟨hwa, h⟩))
    · exact Or.inl (A.bank_closure (hin _ hwr) hne h.symm (A.shrink h₁ hwa))
    · have hL : A.LeftAt q p w := by
        change 0 < sideValue (A.dev q) (A.dev p) (A.dev w)
        rw [side_reverse]
        exact neg_pos.mpr h
      exact Or.inr (subset_closure (h₂ ⟨hwb, hL⟩))
  exact interior_maximal hsub isOpen_ball (mem_ball_self hd)

/-- A straight wall with a free neighborhood has a well-defined
region on each side. Both closures reach both endpoints. -/
theorem wall_banks (A : Atlas D) {U S : Set D} {p q : D}
    (h : A.Wall S p q) (around : A.Around U S) : Nonempty (A.BanksOfWall U S p q) := by
  obtain ⟨hc, hn, hp, hq, hne, hz⟩ := A.wall_data h
  have hi := A.wall_inside h
  have hz' (x : D) (hx : x ∈ S) : sideValue (A.dev q) (A.dev p) (A.dev x) = 0 := by
    rw [side_reverse, hz _ hx, neg_zero]
  obtain ⟨B, hB⟩ := A.along_wall hc hn hi hne hz around
  obtain ⟨F, hF⟩ := A.along_wall hc hn hi hne.symm hz' around
  have h₁ : S ⊆ closure B.pts :=
    fun z hs => A.bank_closure (hi hs) hne (hz _ hs) (A.attends hB hs)
  have h₂ : S ⊆ closure F.pts :=
    fun z hs => A.bank_closure (hi hs) hne.symm (hz' _ hs) (A.attends hF hs)
  have h₃ := closure_minimal h₁ isClosed_closure
  have h₄ := closure_minimal h₂ isClosed_closure
  refine ⟨B, F, h₃ hp, h₃ hq, h₄ hp, h₄ hq, hB, hF, ?_, ?_, h₁, h₂⟩
  · obtain ⟨o, ho⟩ := hn
    obtain ⟨a, ha, hleft⟩ := hB o ho
    obtain ⟨b, hb, hright⟩ := hF o ho
    refine ⟨o, ho, ?_⟩
    intro r hr
    obtain ⟨w, z, hw, hz', hm, hw', hz''⟩ := A.opposite (hi ho) hne (hz o ho)
      (min r (min a b)) (lt_min hr (lt_min ha hb))
    obtain ⟨hwr, hwa⟩ := lt_min_iff.mp hw
    obtain ⟨hzr, hzb⟩ := lt_min_iff.mp hz'
    exact ⟨w, hleft w (lt_min_iff.mp hwa).1 hw', z, hright z (lt_min_iff.mp hzb).2 hz'',
      hwr, hzr, hm, hw'⟩
  · intro z hzs
    exact A.together (hi hzs) hne (A.attends hB hzs) (A.attends hF hzs)

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.wall_banks

