module

public import GPProof.Envelope

/-!
# Creases, chords and the subdivision
-/

@[expose] public section

/-! ## Crease -/
section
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
end
end

/-! ## Pieces -/
section
/-!
Interface for cutting a physical disk by finitely many disjoint open
segments. The face data have no angles, forces, convex functions or
numerical inequalities about graph costs. The orientation convention is
that every boundary side has the disk on its left.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {V I : Type} {M : Finset D}

def Banks.Sectors (B : Banks R A) : Prop :=
  ∀ x, A.inside x → ∀ v, ‖v‖ = 1 → ∀ L : A.Line x v,
    LocalSectors (fun i t => B.gap i (L.move t)) L.lo L.hi

def Banks.lines [CompactSpace D] (B : Banks R A) (sectors : B.Sectors)
    {u : D → ℝ} (h : A.Greatest B.old u) (d : Direction R) :
    PhysicalLines D R.E d.index :=
  let f : Flow A d.d := ⟨d.unit,fun x hx => Classical.choice (A.line_exists x hx _ d.unit)⟩
  { toChords := f.chords
    gap := B.gap
    bound := R.n + 1
    finite := fun i z h => Nat.lt_succ_of_le (B.finite i z h)
    closed := B.closed
    meet := B.meet
    jump := d.jump
    old := B.old
    raised := u
    affine := by
      intro i
      obtain ⟨c,hc⟩ := B.old_affine i
      refine ⟨form R.u (R.X i) (R.Y i) (Complex.I * d.d), c, ?_⟩
      intro z hz
      rw [hc z hz,form_split d.unit,d.slope,d.intSlope]
      rfl
    local_old := f.convex B.old_convex
    local_raised := f.convex h.1
    grow := fun x _ => h.2.2 _ B.old_convex (fun _ _ => rfl) x
    fixed := h.2.1
    sectors := by
      intro x hx
      change A.inside x at hx
      simpa only [Flow.chords, hx, dite_true] using sectors x hx d.d d.unit (f.lines x hx) }

/-- Marked positions and gap order on the completed boundary. -/
structure Rim (B : Banks R A) (M : Finset D) where
  onBoundary : ∀ i ∈ M, ¬ A.inside i
  terminal : ∀ i ∈ M, A.dev i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, A.dev (original i) = R.p i

variable {rim : Rim B M}

/-- An open face for each interior dual vertex. Exterior leaves have
empty faces, and anchors just inside the corresponding side. -/
structure Cut (rim : Rim B M) (S : Set D) (V I : Type*) where
  G : Network V (↥M) I R.n
  marks : G.original = rim.original
  length : ∀ e ∈ G.edges, G.length e = dist (A.dev (G.source e)) (A.dev (G.target e))
  inc : G.Incidence
  tree : G.RootedDual
  cell : V → Set D
  op : ∀ f, IsOpen (cell f)
  connected : ∀ f, IsPreconnected (cell f)
  inward : ∀ f z, z ∈ cell f → A.inside z
  avoids : ∀ f z, z ∈ cell f → z ∉ S
  anchor : V → D
  inside : ∀ f, A.inside (anchor f)
  inner : ∀ f, (¬ ∃ j, G.exterior f j) → anchor f ∈ cell f
  outer : ∀ f i, G.exterior f i → B.gap i (anchor f) ∧ cell f = ∅ ∧
    ∀ j, B.gap j (anchor f) → j = i
  path : ∀ f g, G.adjacent f g → ∃ c : ℝ → D, Continuous c ∧ c 0 = anchor f ∧ c 1 = anchor g ∧
    ∀ t, A.inside (c t) ∧ c t ∈ interior (closure (cell f) ∪ closure (cell g))

  edges : ∀ e ∈ G.edges,
    let p : D := G.source e
    let q : D := G.target e
    let f := G.left e
    let g := G.right e
    p ∈ closure (cell f) ∧ q ∈ closure (cell f) ∧
    ((p ∈ closure (cell g) ∧ q ∈ closure (cell g) ∧
      ∃ o ∈ closure (cell g), A.inside o ∧
        ∀ r : ℝ, 0 < r → ∃ w ∈ cell f, ∃ z ∈ cell g,
          dist w o < r ∧ dist z o < r ∧ A.dev w + A.dev z = 2 * A.dev o ∧
          0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)) ∨
     (∃ i, G.exterior g i ∧ B.gap i p ∧ B.gap i q ∧
        ∃ w ∈ cell f, B.gap i w ∧ 0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)))

namespace Cut
variable {S : Set D} (J : Cut rim S V I)

def realization : Realization J.G (insert a P) where
  p := fun z => A.dev z
  mem := fun z => rim.terminal _ z.property
  covers := by
    intro x hx
    rw [← R.covers] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨i,le, by rw [J.marks]; exact rim.sites i le⟩
  length := J.length

/-- Coordinate choices, made only after the cut has been constructed. -/
structure Planes (u : D → ℝ) where
  x : V → ℝ
  y : V → ℝ
  c : V → ℝ
  formula : ∀ f z, z ∈ closure (J.cell f) →
    u z = form R.u (x f) (y f) (A.dev z) + c f
  outside : ∀ f j, J.G.exterior f j → x f = (R.X j : ℝ) ∧ y f = (R.Y j : ℝ) ∧
    ∀ z, B.gap j z → B.old z = form R.u (x f) (y f) (A.dev z) + c f

variable {J} {u : D → ℝ} (L : J.Planes u)

theorem Planes.jump (h : A.Greatest B.old u) (e : I) (he : e ∈ J.G.edges) :
    ∃ k : ℝ, 0 ≤ k ∧ vec R.u (L.x (J.G.left e)) (L.y (J.G.left e)) -
      vec R.u (L.x (J.G.right e)) (L.y (J.G.right e)) =
      (k : ℂ) * (J.realization.p (J.G.source e) - J.realization.p (J.G.target e)) := by
  let f := J.G.left e
  let g := J.G.right e
  let p : D := J.G.source e
  let q : D := J.G.target e
  obtain ⟨hp,hq,H⟩ := J.edges e he
  have ep := (L.formula f p hp).symm
  have eq := (L.formula f q hq).symm
  rcases H with ⟨hp',hq',o,ho,hi,near⟩ | ⟨i,hi,hpi,hqi,w,hw,hwi,hw'⟩
  · apply normal_jump (ep.trans (L.formula g p hp')) (eq.trans (L.formula g q hq'))
    apply interior_test h.1 o hi (L.formula g o ho)
    intro r hr
    obtain ⟨w,hw,z,hz,h₁,h₂,h₃,h₄⟩ := near r hr
    exact ⟨w,z,h₁,h₂,h₃,h₄,L.formula f w (subset_closure hw),L.formula g z (subset_closure hz)⟩
  · obtain ⟨_,_,old⟩ := L.outside g i hi
    have bp := h.2.1 p (rim.onBoundary p (J.G.source e).property)
    have bq := h.2.1 q (rim.onBoundary q (J.G.target e).property)
    apply normal_jump (ep.trans (bp.trans (old p hpi))) (eq.trans (bq.trans (old q hqi)))
    refine ⟨A.dev w, hw', ?_⟩
    rw [← old w hwi, ← L.formula f w (subset_closure hw)]
    exact h.2.2 _ B.old_convex (fun _ _ => rfl) w

def Planes.dissection (h : A.Greatest B.old u) :
    Dissection (insert a P) R.u R.p R.n R.X R.Y V (↥M) I where
  G := J.G
  realize := J.realization
  sites := by
    intro i hi
    rw [J.marks]
    exact rim.sites i hi
  tree := J.tree
  inc := J.inc
  x := L.x
  y := L.y
  outer := fun f j h => ⟨(L.outside f j h).1,(L.outside f j h).2.1⟩
  jump := L.jump h

def Planes.paths [CompactSpace D] (h : A.Greatest B.old u) (hs : B.Sectors) (d : Direction R) :
    PhysicalPaths (B.lines hs h d) J.G.adjacent J.G.exterior
      (fun f => d.select (L.x f) (L.y f)) where
  face := fun f => closure (J.cell f)
  closed := fun _ => isClosed_closure
  affine := by
    intro f
    refine ⟨form R.u (L.x f) (L.y f) (Complex.I*d.d), L.c f, ?_⟩
    intro z hz
    change u z = _
    rw [L.formula f z hz,form_split d.unit,d.slope]
    rfl
  anchor := J.anchor
  inside := J.inside
  inner := fun f hf => interior_maximal subset_closure (J.op f) (J.inner f hf)
  outer := by
    intro f i hi
    refine ⟨?_,(J.outer f i hi).2.2⟩
    rw [(L.outside f i hi).1,(L.outside f i hi).2.1,d.intSlope]
  path := J.path

theorem Planes.data [CompactSpace D] (L : J.Planes u) (h : A.Greatest B.old u)
    (hs : B.Sectors) : HasPhysicalData (insert a P) R :=
  ⟨V,↥M,I,D,_,L.dissection h,B.lines hs h R.firstAxis,B.lines hs h R.secondAxis,
   ⟨L.paths h hs R.firstAxis⟩,⟨L.paths h hs R.secondAxis⟩⟩

end Cut
end GilbertPollak.Plane
end
end

/-! ## Envelope -/
section
/-!
The greatest continuous locally convex height on a compact flat disk,
with fixed boundary data admitting one continuous locally convex extension.

The maximum principle uses the rightmost maximizer in developed coordinates.
All local competitors share the same short straight segments in a chart.
This gives a common midpoint radius and, together with radial segments at
the boundary, a common upper estimate for the pointwise supremum.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
open scoped Topology

variable {D : Type*} [MetricSpace D] {A : Atlas D}

/-- Local midpoint inequalities suffice on any continuous lift of a
straight parametrized segment, even when its endpoints are on the boundary. -/
theorem ConvexHeight.straight_secant {u : D → ℝ} (hu : A.ConvexHeight u)
    {p : ℝ → D} {a b : ℝ} {w v : ℂ}
    (hc : ContinuousOn p (Icc a b))
    (hi : ∀ t ∈ Ioo a b, A.inside (p t))
    (hs : ∀ t ∈ Icc a b, A.dev (p t) = w + t • v) :
    Rows.ChordConvex (u ∘ p) a b := by
  apply Rows.ChordConvex.of_local_midpoints (hu.1.comp_continuousOn hc)
  intro t hl hr
  obtain ⟨d, hd, hm⟩ := hu.2 _ (hi _ ⟨hl, hr⟩)
  have ht : t ∈ Icc a b := ⟨hl.le, hr.le⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousOn_iff.mp hc t ht d hd
  refine ⟨δ, hδ, ?_⟩
  intro e he heδ h₁ h₂
  have hm₁ : t-e ∈ Icc a b := ⟨h₁, by linarith⟩
  have hm₂ : t+e ∈ Icc a b := ⟨by linarith, h₂⟩
  have hleft := hnear _ hm₁ (by
    rw [Real.dist_eq, show t-e-t = -e by ring, abs_neg, abs_of_pos he]
    exact heδ)
  have hright := hnear _ hm₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]
    exact heδ)
  apply hm _ _ hleft hright
  rw [hs _ hm₁, hs _ hm₂, hs _ ht, add_add_add_comm, ← add_smul,
    show t-e+(t+e) = t+t by ring, add_smul, two_mul, add_add_add_comm]

/-- An interior maximum forces equality at both ends of each sufficiently
short diameter. This excludes an interior rightmost maximizer. -/
theorem ConvexHeight.boundary_bound [CompactSpace D] {u : D → ℝ} (hu : A.ConvexHeight u)
    {M : ℝ} (hb : ∀ x, ¬ A.inside x → u x ≤ M) (x : D) : u x ≤ M := by
  obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ hu.1.continuousOn
  have top (y : D) : u y ≤ u z := hmax (mem_univ _)
  let S := {y | u y = u z}
  have hs : IsCompact S := (isClosed_eq hu.1 continuous_const).isCompact
  obtain ⟨o, ho, hright⟩ := hs.exists_isMaxOn ⟨z, rfl⟩
    (Complex.continuous_re.comp A.continuous).continuousOn
  change u o = u z at ho
  by_cases hin : A.inside o
  · obtain ⟨d, hd, hmid⟩ := hu.2 o hin
    obtain ⟨r, hr, _, hiso, honto⟩ := A.chart o hin
    obtain ⟨s, hs₀, hsd⟩ := exists_between (lt_min hd hr)
    obtain ⟨hsd, hsr⟩ := lt_min_iff.mp hsd
    have hplus : dist (A.dev o + (s : ℂ)) (A.dev o) = s := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    have hminus : dist (A.dev o - (s : ℂ)) (A.dev o) = s := by
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hs₀.le]
    obtain ⟨y, hy, hey⟩ := honto _ (mem_ball.mpr (hplus.trans_lt hsr))
    obtain ⟨w, hw, hew⟩ := honto _ (mem_ball.mpr (hminus.trans_lt hsr))
    have hy' : dist y o < d := by
      rw [← hiso y hy o (mem_ball_self hr), hey, hplus]
      exact hsd
    have hw' : dist w o < d := by
      rw [← hiso w hw o (mem_ball_self hr), hew, hminus]
      exact hsd
    have hh := hmid y w hy' hw' (by rw [hey, hew]; ring)
    have hyS : y ∈ S := show u y = u z by linarith [top y, top w]
    have hle : (A.dev y).re ≤ (A.dev o).re := hright hyS
    rw [hey, Complex.add_re, Complex.ofReal_re] at hle
    linarith
  · exact (top x).trans (ho.symm.le.trans (hb o hin))

variable (A)

/-- A single chart and radius give a continuous short segment through
the center and any nearby point. The opposite point is uniquely determined
within this chart, independent of all choices of lifts on other sheets. -/
private theorem short_segments (x : D) (hx : A.inside x) :
    ∃ r > 0, ∀ y, dist y x < r → ∃ (p : ℝ → D) (v : ℂ),
      p 0 = x ∧ p (dist y x) = y ∧
      ContinuousOn p (Icc (-r) r) ∧ (∀ t ∈ Icc (-r) r, A.inside (p t)) ∧
      (∀ t ∈ Icc (-r) r, A.dev (p t) = A.dev x + t • v) ∧
      ∀ z, dist z x < r → A.dev y + A.dev z = 2 * A.dev x → p (-dist y x) = z := by
  obtain ⟨R, hR, hinside, hiso, honto⟩ := A.chart x hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  refine ⟨r, hr, ?_⟩
  intro y hy
  have hxB : x ∈ ball x R := mem_ball_self hR
  have hyB : y ∈ ball x R := mem_ball.mpr (hy.trans hrR)
  let v := NormedSpace.normalize (A.dev y - A.dev x)
  have hv : ‖v‖ ≤ 1 := by
    by_cases h : A.dev y - A.dev x = 0
    · simp [v, h]
    · exact (NormedSpace.norm_normalize h).le
  have he : dist y x • v = A.dev y - A.dev x := by
    rw [← hiso y hyB x hxB, dist_eq_norm]
    exact NormedSpace.norm_smul_normalize _
  have lift (t : ℝ) : ∃ z, t ∈ Icc (-r) r →
      z ∈ ball x R ∧ A.dev z = A.dev x + t • v := by
    by_cases ht : t ∈ Icc (-r) r
    · have hdev : A.dev x + t • v ∈ ball (A.dev x) R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans_lt
          ((abs_le.mpr ht).trans_lt hrR)
      obtain ⟨z, hz⟩ := honto _ hdev
      exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h => (ht h).elim⟩
  let p (t : ℝ) := (lift t).choose
  have h (t : ℝ) (ht : t ∈ Icc (-r) r) :
      p t ∈ ball x R ∧ A.dev (p t) = A.dev x + t • v := (lift t).choose_spec ht
  have unique (t : ℝ) (ht : t ∈ Icc (-r) r) (z : D) (hz : z ∈ ball x R)
      (heq : A.dev x + t • v = A.dev z) : p t = z := by
    apply dist_eq_zero.mp
    rw [← hiso _ (h t ht).1 z hz, (h t ht).2, heq, dist_self]
  have hd : 0 ≤ dist y x := dist_nonneg
  refine ⟨p, v, unique 0 ⟨by linarith, hr.le⟩ x hxB (by simp),
    unique _ ⟨by linarith, hy.le⟩ y hyB (by rw [he, add_sub_cancel]),
    ?_, fun t ht => hinside _ (h t ht).1, fun t ht => (h t ht).2, ?_⟩
  · apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro s hs hst
    rw [← hiso _ (h s hs).1 _ (h t ht).1, (h s hs).2, (h t ht).2,
      dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [Real.dist_eq] at hst
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans_lt hst
  · intro z hz hsum
    apply unique _ ⟨by linarith, by linarith⟩ z (mem_ball.mpr (hz.trans hrR))
    rw [neg_smul, he, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← two_mul, ← hsum,
      add_sub_cancel_left]

/-- The radius in the midpoint inequality may be chosen independently
of the locally convex function. -/
theorem uniform_midpoint (x : D) (hx : A.inside x) :
    ∃ d > 0, ∀ u, A.ConvexHeight u → ∀ y z, dist y x < d → dist z x < d →
      A.dev y + A.dev z = 2 * A.dev x → 2 * u x ≤ u y + u z := by
  obtain ⟨r, hr, h⟩ := A.short_segments x hx
  refine ⟨r, hr, ?_⟩
  intro u hu y z hy hz hsum
  obtain ⟨p, v, h₀, h₁, hc, hi, hs, hopp⟩ := h y hy
  have hz' := hopp z hz hsum
  rcases dist_nonneg (x := y) (y := x) |>.eq_or_lt with he | hd
  · rw [← h₁, ← hz', ← he, neg_zero, h₀, two_mul]
  have hcv := hu.straight_secant hc (fun t ht => hi t ⟨ht.1.le, ht.2.le⟩) hs
  have hle := hcv (-dist y x) 0 (dist y x) (by linarith) (neg_lt_zero.mpr hd) hd hy.le
  simp only [Function.comp_apply, h₀, h₁, hz'] at hle
  apply le_of_mul_le_mul_right _ hd
  linarith

/-- Both a chart center and a boundary sector have the radial extension
property. Only the latter needs a separate hypothesis. -/
private theorem all_radial (hr : A.Radial) (x : D) :
    ∃ r > 0, ∀ y, A.inside y → dist y x < r → ∃ (p : ℝ → D) (v : ℂ),
      p 0 = x ∧ p (dist y x) = y ∧
      ContinuousOn p (Icc 0 r) ∧ (∀ t ∈ Ioo 0 r, A.inside (p t)) ∧
      (∀ t ∈ Icc 0 r, A.dev (p t) = A.dev x + t • v) := by
  by_cases hx : A.inside x
  · obtain ⟨r, hr', h⟩ := A.short_segments x hx
    have sub : Icc 0 r ⊆ Icc (-r) r := fun _ ht => ⟨(neg_nonpos.mpr hr'.le).trans ht.1, ht.2⟩
    refine ⟨r, hr', ?_⟩
    intro y _ hy
    obtain ⟨p, v, h₀, h₁, hc, hi, hs, _⟩ := h y hy
    exact ⟨p, v, h₀, h₁, hc.mono sub, fun t ht => hi t (sub ⟨ht.1.le, ht.2.le⟩),
      fun t ht => hs t (sub ht)⟩
  · exact hr x hx

/-- A cone with apex value b at x bounds all competitors whose value
at x is at most b and whose global upper bound is M. -/
private theorem radial_estimate (hr : A.Radial) (x : D) :
    ∃ r > 0, ∀ y, A.inside y → dist y x < r → ∀ u, A.ConvexHeight u →
      ∀ b M : ℝ, u x ≤ b → (∀ z, u z ≤ M) →
        u y ≤ (M-b) * dist y x / r + b := by
  obtain ⟨r, hr', h⟩ := A.all_radial hr x
  refine ⟨r, hr', ?_⟩
  intro y hi hy u hu b M hb hM
  rcases eq_or_ne y x with rfl | hne
  · simpa using hb
  obtain ⟨p, v, h₀, h₁, hc, hi', hs⟩ := h y hi hy
  have hsec := hu.straight_secant hc hi' hs 0 (dist y x) r le_rfl (dist_pos.mpr hne) hy le_rfl
  simp only [Function.comp_apply, h₀, h₁] at hsec
  rw [← sub_le_iff_le_add, le_div_iff₀ hr']
  have hleft := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hy.le)
  have hright := mul_le_mul_of_nonneg_right (hM (p r)) (dist_nonneg (x := y) (y := x))
  linarith

/-- The pointwise supremum of all locally convex continuous extensions
is itself a locally convex continuous extension. No choice or continuity
of a global line family is needed. -/
theorem greatest_exists [CompactSpace D] (A : Atlas D) (hr : A.Radial)
    {g : D → ℝ} (hg : A.ConvexHeight g) : ∃ u, A.Greatest g u := by
  let S (x : D) := {t : ℝ | ∃ f : D → ℝ, A.ConvexHeight f ∧
    (∀ y, ¬ A.inside y → f y = g y) ∧ f x = t}
  have ne (x : D) : (S x).Nonempty := ⟨g x, g, hg, fun _ _ => rfl, rfl⟩
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hg.1.continuousOn
  have bound (f : D → ℝ) (hf : A.ConvexHeight f)
      (hb : ∀ y, ¬ A.inside y → f y = g y) : ∀ y, f y ≤ M := by
    apply hf.boundary_bound
    intro y hy
    rw [hb y hy]
    exact hM (mem_image_of_mem _ (mem_univ _))
  have bdd (x : D) : BddAbove (S x) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨f, hf, hb, rfl⟩
    exact bound f hf hb x
  let u (x : D) := sSup (S x)
  have grow (f : D → ℝ) (hf : A.ConvexHeight f)
      (hb : ∀ y, ¬ A.inside y → f y = g y) (x : D) : f x ≤ u x :=
    le_csSup (bdd x) ⟨f, hf, hb, rfl⟩
  have hgrow := grow g hg (fun _ _ => rfl)
  have fixed (x : D) (hx : ¬ A.inside x) : u x = g x := by
    refine le_antisymm (csSup_le (ne x) ?_) (hgrow x)
    rintro _ ⟨f, _, hb, rfl⟩
    exact (hb x hx).le
  refine ⟨u, ⟨?_, ?_⟩, fixed, grow⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨_, ⟨f, hf, hb, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (ne x) ha
      exact ((tendsto_order.mp (hf.1.continuousAt (x := x)).tendsto).1 a hlt).mono
        (fun y h => h.trans_le (grow f hf hb y))
    · intro b hb
      obtain ⟨r, hr', hcone⟩ := A.radial_estimate hr x
      let w (y : D) := (M-u x) * dist y x / r + u x
      have hw : Continuous w :=
        ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _).add
          continuous_const
      have hw' : ∀ᶠ y in 𝓝 x, w y < b :=
        (tendsto_order.mp (hw.continuousAt (x := x)).tendsto).2 b (by simpa [w] using hb)
      have hg' : ∀ᶠ y in 𝓝 x, g y < b :=
        (tendsto_order.mp (hg.1.continuousAt (x := x)).tendsto).2 b ((hgrow x).trans_lt hb)
      have hnear : ∀ᶠ y in 𝓝 x, dist y x < r := ball_mem_nhds x hr'
      refine (hnear.and (hw'.and hg')).mono ?_
      rintro y ⟨hy, hwy, hgy⟩
      by_cases hi : A.inside y
      · refine lt_of_le_of_lt (csSup_le (ne y) ?_) hwy
        rintro _ ⟨f, hf, hf', rfl⟩
        exact hcone y hi hy f hf (u x) M (grow f hf hf' x) (bound f hf hf')
      · exact (fixed y hi).trans_lt hgy
  · intro x hx
    obtain ⟨r, hr', hm⟩ := A.uniform_midpoint x hx
    refine ⟨r, hr', ?_⟩
    intro y z hy hz hsum
    have h : u x ≤ (u y + u z) / 2 := by
      apply csSup_le (ne x)
      rintro _ ⟨f, hf, hb, rfl⟩
      linarith [hm f hf y z hy hz hsum, grow f hf hb y, grow f hf hb z]
    linarith

end GilbertPollak.Plane.Atlas
end
end

/-! ## FiniteChords -/
section
/-!
Finiteness of open straight chords between marked points of a flat disk.
Only a local finite-fiber condition at the starting marks is needed.
All points and sets of points are intrinsic to the disk.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas

open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- Finitely many lifts of each developed point in some neighborhood of
each mark. A finite cover by injective sectors suffices. -/
def FiniteSectors (M : Finset D) : Prop :=
  ∀ a ∈ M, ∃ r > 0, ∀ w : ℂ, {z : D | dist z a < r ∧ A.dev z = w}.Finite

theorem finiteSectors_of_cover (M : Finset D)
    (h : ∀ a ∈ M, ∃ r > 0, ∃ K : Set (Set D), K.Finite ∧ ball a r ⊆ ⋃₀ K ∧
      ∀ U ∈ K, InjOn A.dev U) : A.FiniteSectors M := by
  intro a ha
  obtain ⟨r, hr, K, hK, hcov, hinj⟩ := h a ha
  refine ⟨r, hr, ?_⟩
  intro w
  let fiber (U : Set D) := {z ∈ U | A.dev z = w}
  have hf (U : Set D) (hU : U ∈ K) : (fiber U).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hinj U hU hx.1 hy.1 (hx.2.trans hy.2.symm)
  apply (hK.biUnion hf).subset
  intro z hz
  obtain ⟨U, hU, hmem⟩ := hcov hz.1
  exact mem_biUnion hU (show z ∈ fiber U from ⟨hmem, hz.2⟩)

/-- The interiors of straight segments with both endpoints in M, taken
as subsets of D. Different parametrizations contribute only once. -/
def chordSets (M : Finset D) : Set (Set D) :=
  {S | ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo ∈ M ∧ L.move L.hi ∈ M ∧ S = L.move '' Ioo L.lo L.hi}

/-- Two continuous interior lifts of the same path that meet once
must agree everywhere on a connected parameter interval. -/
theorem lifts_eqOn {I : Set ℝ} (hI : IsPreconnected I) {p q : ℝ → D}
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hi : ∀ t ∈ I, A.inside (p t))
    (hdev : ∀ t ∈ I, A.dev (p t) = A.dev (q t))
    {s : ℝ} (hs : s ∈ I) (he : p s = q s) : EqOn p q I := by
  intro t ht
  have h : p s = q s ↔ p t = q t := by
    refine hI.induction₂ (fun u v => p u = q u ↔ p v = q v) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hs ht
    intro u hu
    have close (r : ℝ) (hr : 0 < r) : ∃ d > 0, ∀ v ∈ I, dist v u < d →
        dist (p v) (p u) < r ∧ dist (q v) (q u) < r := by
      obtain ⟨a, ha, hp'⟩ := Metric.continuousOn_iff.mp hp u hu r hr
      obtain ⟨b, hb, hq'⟩ := Metric.continuousOn_iff.mp hq u hu r hr
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro v hv h
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
      exact ⟨hp' v hv h₁, hq' v hv h₂⟩
    apply Metric.mem_nhdsWithin_iff.mpr
    by_cases h : p u = q u
    · obtain ⟨r, hr, _, hball, _⟩ := A.chart _ (hi _ hu)
      obtain ⟨d, hd, hc⟩ := close r hr
      refine ⟨d, hd, ?_⟩
      intro v hv
      obtain ⟨h₁, h₂⟩ := hc v hv.2 hv.1
      rw [← h] at h₂
      have h' := hball _ h₁ _ h₂
      rw [hdev v hv.2, dist_self] at h'
      exact ⟨fun _ => dist_eq_zero.mp h'.symm, fun _ => h⟩
    · have hpos := dist_pos.mpr h
      obtain ⟨d, hd, hc⟩ := close (dist (p u) (q u) / 2) (by linarith)
      refine ⟨d, hd, ?_⟩
      intro v hv
      obtain ⟨h₁, h₂⟩ := hc v hv.2 hv.1
      refine ⟨fun h₀ => False.elim (h h₀), ?_⟩
      intro hv'
      rw [dist_comm, hv'] at h₁
      exfalso
      linarith [dist_triangle (p u) (q v) (q u)]
  exact h.mp he

/-- Arclength and direction are fixed by the ordered endpoints whenever
a chord exists. -/
private def spanLength (a b : D) := dist (A.dev b) (A.dev a)

private def direction (a b : D) : ℂ :=
  (A.spanLength a b)⁻¹ • (A.dev b - A.dev a)

private def domain (a b : D) := Ioo (0 : ℝ) (A.spanLength a b)

/-- A reparametrized chord starts at time zero. -/
private structure Lifted (a b : D) (p : ℝ → D) : Prop where
  continuous : ContinuousOn p (A.domain a b)
  inside : ∀ t ∈ A.domain a b, A.inside (p t)
  dev : ∀ t ∈ A.domain a b, A.dev (p t) = A.dev a + t • A.direction a b
  near : ∀ t ∈ A.domain a b, dist (p t) a ≤ t

private def pairChords (a b : D) : Set (Set D) :=
  {S | 0 < A.spanLength a b ∧ ∃ p, A.Lifted a b p ∧ S = p '' A.domain a b}

private theorem normalize {x : D} {v : ℂ} (hv : ‖v‖ = 1) (L : A.Line x v) :
    L.move '' Ioo L.lo L.hi ∈ A.pairChords (L.move L.lo) (L.move L.hi) := by
  let a := L.move L.lo
  let b := L.move L.hi
  have hlt : L.lo < L.hi := L.bounds.1.trans L.bounds.2
  have h₀ : A.dev a = A.dev x + L.lo • v := L.straight _ ⟨le_rfl, hlt.le⟩
  have h₁ : A.dev b = A.dev x + L.hi • v := L.straight _ ⟨hlt.le, le_rfl⟩
  have hdiff : A.dev b - A.dev a = (L.hi-L.lo) • v := by
    rw [h₁, h₀, add_sub_add_left_eq_sub, sub_smul]
  have hlen : A.spanLength a b = L.hi - L.lo := by
    rw [spanLength, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hv, mul_one,
      abs_of_pos (sub_pos.mpr hlt)]
  have hdir : A.direction a b = v := by
    rw [direction, hlen, hdiff, inv_smul_smul₀ (sub_pos.mpr hlt).ne']
  let p := fun t => L.move (L.lo + t)
  have hparam (t : ℝ) (ht : t ∈ A.domain a b) :
      L.lo < L.lo+t ∧ L.lo+t < L.hi := by
    obtain ⟨hl, hr⟩ := ht
    rw [hlen] at hr
    constructor <;> linarith
  have hclose (t : ℝ) (ht : t ∈ A.domain a b) : L.lo+t ∈ Icc L.lo L.hi :=
    ⟨(hparam t ht).1.le, (hparam t ht).2.le⟩
  refine ⟨hlen.symm ▸ sub_pos.mpr hlt, p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro u hu hdist
    have H := L.length _ (hclose u hu) _ (hclose t ht)
    rw [add_sub_add_left_eq_sub, ← Real.dist_eq] at H
    exact H.trans_lt hdist
  · intro t ht
    exact L.interior _ (hparam t ht).1 (hparam t ht).2
  · intro t ht
    change A.dev (L.move (L.lo+t)) = A.dev a + t • A.direction a b
    rw [L.straight _ (hclose t ht), h₀, hdir, add_smul, add_assoc]
  · intro t ht
    have H := L.length _ (hclose t ht) _ ⟨le_rfl, hlt.le⟩
    rw [add_sub_cancel_left, abs_of_pos ht.1] at H
    exact H
  · ext y
    constructor
    · rintro ⟨u, ⟨hl, hr⟩, rfl⟩
      refine ⟨u-L.lo, ⟨sub_pos.mpr hl, ?_⟩, ?_⟩
      · change u-L.lo < A.spanLength a b
        rw [hlen]
        linarith
      · simp [p]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨L.lo+u, hparam u hu, rfl⟩

/-- For a fixed ordered pair, evaluate a short distance after the
initial endpoint. Each possible intrinsic value determines at most one
open chord, by uniqueness of the interior lift. -/
private theorem finite_pair {a b : D} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℂ, {z : D | dist z a < r ∧ A.dev z = w}.Finite) :
    (A.pairChords a b).Finite := by
  by_cases hab : 0 < A.spanLength a b
  · let t := min (A.spanLength a b / 2) (r/2)
    have ht : t ∈ A.domain a b := by
      have h₀ : t ≤ A.spanLength a b / 2 := min_le_left _ _
      exact ⟨lt_min (by linarith) (by linarith), by linarith⟩
    have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let w := A.dev a + t • A.direction a b
    let B := {z : D | dist z a < r ∧ A.dev z = w}
    have hB : B.Finite := hf w
    let C (z : D) : Set (Set D) :=
      {S | ∃ p, A.Lifted a b p ∧ p t = z ∧ S = p '' A.domain a b}
    have one (z : D) : (C z).Subsingleton := by
      rintro _ ⟨p, hp, hpz, rfl⟩ _ ⟨q, hq, hqz, rfl⟩
      have he := A.lifts_eqOn (I := A.domain a b) isPreconnected_Ioo
        hp.continuous hq.continuous hp.inside
        (fun u hu => (hp.dev u hu).trans (hq.dev u hu).symm) ht (hpz.trans hqz.symm)
      exact he.image_eq
    apply (hB.biUnion (t := C) (fun z _ => (one z).finite)).subset
    rintro S ⟨_, p, hp, hS⟩
    have hz : p t ∈ B := ⟨(hp.near t ht).trans_lt htr, hp.dev t ht⟩
    exact mem_biUnion hz (show S ∈ C (p t) from ⟨p, hp, rfl, hS⟩)
  · apply (Set.finite_empty (α := Set D)).subset
    exact fun _ h => False.elim (hab h.1)

/-- The set of all possible open chords is finite, including every
distinct lift between boundary marks. -/
theorem finite_chords (A : Atlas D) (M : Finset D) (sector : A.FiniteSectors M) :
    (A.chordSets M).Finite := by
  have H (a : D) (ha : a ∈ (M : Set D)) :
      (⋃ b ∈ (M : Set D), A.pairChords a b).Finite := by
    obtain ⟨r, hr, hf⟩ := sector a ha
    exact M.finite_toSet.biUnion (fun _ _ => A.finite_pair hr hf)
  apply (M.finite_toSet.biUnion H).subset
  rintro S ⟨x, v, hv, L, ha, hb, rfl⟩
  apply mem_biUnion (show L.move L.lo ∈ (M : Set D) from ha)
  apply mem_biUnion (show L.move L.hi ∈ (M : Set D) from hb)
  exact A.normalize hv L

end GilbertPollak.Plane.Atlas
end
end

/-! ## Ends -/
section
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
end
end

/-! ## Crossing -/
section
/-!
No transverse meeting of affine chords at a nonaffine point.

The local argument uses a common supporting plane and a common supporting
line for its contacts. The global argument continues two parallel lifts
through their shared points in the intrinsic metric.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set

variable {D : Type*} [MetricSpace D]

/-- The height along the open chord is affine in the straight parameter. -/
def AlongAffine (A : Atlas D) (u : D → ℝ) {x : D} {v : ℂ} (L : A.Line x v) : Prop :=
  ∃ m : ℝ, ∀ t ∈ Ioo L.lo L.hi, u (L.move t) = u x + t * m

variable {A : Atlas D} {x y z : D} {v w : ℂ} {L : A.Line x v} {K : A.Line y w}

private theorem closed_trace_continuous (L : A.Line x v) :
    ContinuousOn L.move (Icc L.lo L.hi) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε hε
  refine ⟨ε, hε, ?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst
  exact (L.length s hs t ht).trans_lt hst

private theorem open_parameter (L : A.Line x v) {t : ℝ} (ht : t ∈ Icc L.lo L.hi)
    (hi : A.inside (L.move t)) : t ∈ Ioo L.lo L.hi := by
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · intro he
    apply L.ends.1
    rwa [he]
  · intro he
    apply L.ends.2
    rwa [← he]

private theorem dev_increment (L : A.Line x v) {s t : ℝ}
    (hs : s ∈ Icc L.lo L.hi) (ht : t ∈ Icc L.lo L.hi) :
    A.dev (L.move t) = A.dev (L.move s) + (t-s) • v := by
  rw [L.straight t ht, L.straight s hs, sub_smul, add_assoc, add_sub_cancel]

/-- The times on the first chord which lie on the closed second chord
form a closed set. At any interior time in this set both parameters are
interior, and matching small increments keeps the lifts together. -/
private theorem shared_subset (hpar : v = w ∨ v = -w)
    (h1 : z ∈ L.move '' Ioo L.lo L.hi) (h2 : z ∈ K.move '' Ioo K.lo K.hi) :
    L.move '' Ioo L.lo L.hi ⊆ K.move '' Ioo K.lo K.hi := by
  let S := Icc L.lo L.hi ∩ L.move ⁻¹' (K.move '' Icc K.lo K.hi)
  have hclosed : IsClosed S :=
    (closed_trace_continuous L).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (closed_trace_continuous K)).isClosed
  have agree (s : ℝ) (hs : s ∈ Ioo L.lo L.hi) (hsS : s ∈ S) :
      L.move s ∈ K.move '' Ioo K.lo K.hi := by
    obtain ⟨t, ht, he⟩ := hsS.2
    exact ⟨t, open_parameter K ht (by rw [he]; exact L.interior s hs.1 hs.2), he⟩
  have extend (s : ℝ) (hs : s ∈ Ioo L.lo L.hi) (hsS : s ∈ S) : s ∈ interior S := by
    obtain ⟨t, ht, he⟩ := agree s hs hsS
    obtain ⟨r, hr, _, hiso, _⟩ := A.chart _ (L.interior s hs.1 hs.2)
    let d := min r (min (t - K.lo) (K.hi - t))
    have hd : 0 < d := lt_min hr (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Filter.inter_mem (isOpen_Ioo.mem_nhds hs)
      (ball_mem_nhds s hd)) ?_
    rintro s' ⟨hs', hnear⟩
    have hdelta : |s'-s| < d := by rwa [mem_ball, Real.dist_eq] at hnear
    obtain ⟨hdr, hd'⟩ := lt_min_iff.mp hdelta
    obtain ⟨t', hdist, hstep⟩ : ∃ t' : ℝ,
        |t'-t| = |s'-s| ∧ (t'-t) • w = (s'-s) • v := by
      rcases hpar with hp | hp
      · exact ⟨t + (s'-s), by rw [add_sub_cancel_left], by rw [add_sub_cancel_left, hp]⟩
      · exact ⟨t + -(s'-s), by rw [add_sub_cancel_left, abs_neg],
          by rw [add_sub_cancel_left, neg_smul, hp, smul_neg]⟩
    have ht' : t' ∈ Icc K.lo K.hi := by
      rw [← hdist] at hd'
      obtain ⟨ha, hb⟩ := lt_min_iff.mp hd'
      constructor <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]
    have hL : L.move s' ∈ ball (L.move s) r :=
      (L.length s' (Ioo_subset_Icc_self hs') s hsS.1).trans_lt hdr
    have ht₀ := Ioo_subset_Icc_self ht
    have hK : K.move t' ∈ ball (L.move s) r := by
      rw [← he, mem_ball]
      exact (K.length t' ht' t ht₀).trans_lt (hdist.trans_lt hdr)
    refine ⟨Ioo_subset_Icc_self hs', t', ht', ?_⟩
    apply dist_eq_zero.mp
    rw [← hiso _ hK _ hL, dev_increment K ht₀ ht',
      dev_increment L hsS.1 (Ioo_subset_Icc_self hs'), he, hstep, dist_self]
  obtain ⟨a, ha, hea⟩ := h1
  have haS : a ∈ S := ⟨Ioo_subset_Icc_self ha,
    show L.move a ∈ K.move '' Icc K.lo K.hi by
      rw [hea]
      exact image_mono Ioo_subset_Icc_self h2⟩
  have sub : Ioo L.lo L.hi ⊆ interior S := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨a, ha, extend a ha haS⟩ ?_
    intro s hs
    exact extend s hs.2 (closure_minimal interior_subset hclosed hs.1)
  rintro _ ⟨s, hs, rfl⟩
  exact agree s hs (interior_subset (sub hs))

/-- The same intrinsic point and the same unoriented direction determine
a unique open chord. Coincidence of developed points alone is insufficient. -/
theorem Line.shared_chord (hpar : v = w ∨ v = -w)
    (h1 : z ∈ L.move '' Ioo L.lo L.hi) (h2 : z ∈ K.move '' Ioo K.lo K.hi) :
    L.move '' Ioo L.lo L.hi = K.move '' Ioo K.lo K.hi := by
  have hr : w = v ∨ w = -v := by
    rcases hpar with h | h
    · exact .inl h.symm
    · exact .inr (by rw [h, neg_neg])
  exact Subset.antisymm (shared_subset hpar h1 h2) (shared_subset hr h2 h1)

/-- On an affine chord the gap to a local lower support is affine and
nonnegative. If it vanishes at an interior time, both nearby half-chords
are contacts. Any supporting line of the contacts therefore contains
the chord direction. -/
private theorem affine_tangent {u : D → ℝ} (hv : ‖v‖ = 1) (hl : A.AlongAffine u L)
    (hz : z ∈ L.move '' Ioo L.lo L.hi) (C : A.DevChart z)
    {r : ℝ} (hr : 0 < r) (hr' : r < C.r) (q : ℂ) (M : ℂ →L[ℝ] ℝ)
    (hlower : ∀ a ∈ closedBall (A.dev z) r,
      (u ∘ C.lift) (A.dev z) + M (a - A.dev z) ≤ (u ∘ C.lift) a)
    (hside : ∀ a ∈ closedBall (A.dev z) r,
      (u ∘ C.lift) a = (u ∘ C.lift) (A.dev z) + M (a - A.dev z) →
      0 ≤ Contact.normal q (a - A.dev z)) :
    Contact.normal q v = 0 := by
  obtain ⟨t, ht, he⟩ := hz
  obtain ⟨m, hm⟩ := hl
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr (lt_min
    (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
  obtain ⟨hsr, hst⟩ := lt_min_iff.mp hs'
  obtain ⟨hsl, hsu⟩ := lt_min_iff.mp hst
  have compare (d : ℝ) (hd : |d| ≤ s) :
      d * M v ≤ d * m ∧ (d * M v = d * m → 0 ≤ d * Contact.normal q v) := by
    have ht' : t+d ∈ Ioo L.lo L.hi := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hd
      constructor <;> linarith
    have hs₀ := Ioo_subset_Icc_self ht
    have hs₁ := Ioo_subset_Icc_self ht'
    have hnear : L.move (t+d) ∈ ball z C.r := by
      have hlen := L.length _ hs₁ _ hs₀
      rw [he, add_sub_cancel_left] at hlen
      exact hlen.trans_lt (hd.trans_lt (hsr.trans hr'))
    have hdev : A.dev (L.move (t+d)) - A.dev z = d • v := by
      rw [dev_increment L hs₀ hs₁, he, add_sub_cancel_left, add_sub_cancel_left]
    have hmem : A.dev (L.move (t+d)) ∈ closedBall (A.dev z) r := by
      rw [mem_closedBall, dist_eq_norm, hdev, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact hd.trans hsr.le
    have hvalue : (u ∘ C.lift) (A.dev (L.move (t+d))) =
        (u ∘ C.lift) (A.dev z) + d * m := by
      simp only [Function.comp_apply, C.lift_dev hnear, C.center]
      rw [← he, hm _ ht', hm _ ht]
      ring
    have hle := hlower _ hmem
    rw [hvalue, hdev, map_smul, smul_eq_mul] at hle
    refine ⟨le_of_add_le_add_left hle, ?_⟩
    intro heq
    have hsupp := hside _ hmem (by rw [hvalue, hdev, map_smul, smul_eq_mul, heq])
    rwa [hdev, map_smul, smul_eq_mul] at hsupp
  obtain ⟨hp, hp'⟩ := compare s (by rw [abs_of_pos hs])
  obtain ⟨hn, hn'⟩ := compare (-s) (by rw [abs_neg, abs_of_pos hs])
  have hpos := hp' (by linarith)
  have hneg := hn' (by linarith)
  exact (mul_eq_zero.mp (show s * Contact.normal q v = 0 by linarith)).resolve_left hs.ne'

/-- In the plane the kernel of this nonzero normal has just two
unit vectors. -/
private theorem axis_unit {q : ℂ} (hq : q ≠ 0) (hv : ‖v‖ = 1)
    (hn : Contact.normal q v = 0) :
    v = ‖q‖⁻¹ • q ∨ v = -(‖q‖⁻¹ • q) := by
  let t := q⁻¹ * v
  change t.im = 0 at hn
  have he : (t.re : ℂ) = t := by simpa [hn] using Complex.re_add_im t
  have hnorm : |t.re| = ‖q‖⁻¹ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
    unfold t
    rw [norm_mul, norm_inv, hv, mul_one]
  have hdir : t.re • q = v := by
    rw [Complex.real_smul, he]
    unfold t
    rw [mul_comm _ q, mul_inv_cancel_left₀ hq]
  rcases le_total 0 t.re with h | h
  · rw [abs_of_nonneg h] at hnorm
    exact .inl (by rw [← hnorm, hdir])
  · rw [abs_of_nonpos h] at hnorm
    exact .inr (by rw [← hnorm, neg_smul, neg_neg, hdir])

/-- At a nonaffine point of a greatest height there is just one
unoriented direction along which an open straight chord can be affine. -/
theorem affine_directions (A : Atlas D) {g u : D → ℝ} (h : A.Greatest g u)
    {x y : D} {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {L : A.Line x v} {K : A.Line y w} (hl : A.AlongAffine u L) (hk : A.AlongAffine u K)
    {z : D} (hz : ¬ A.AffineAt u z)
    (h1 : z ∈ L.move '' Ioo L.lo L.hi) (h2 : z ∈ K.move '' Ioo K.lo K.hi) :
    v = w ∨ v = -w := by
  have hi : A.inside z := by
    obtain ⟨t, ht, he⟩ := h1
    rw [← he]
    exact L.interior t ht.1 ht.2
  obtain ⟨C⟩ := A.devChart z hi
  let r := C.r / 2
  have hr : 0 < r := half_pos C.pos
  have hr' : r < C.r := half_lt_self C.pos
  have hs : closedBall (A.dev z) r ⊆ ball (A.dev z) C.r := closedBall_subset_ball hr'
  have hna := mt (C.affine_iff u (mem_ball_self C.pos)).mpr hz
  obtain ⟨q, M, hqr, hlower, hside, _⟩ := Contact.nonaffine_diameter hr (C.maximal h hr hs)
    (C.convex_pullback h.1 hs (convex_closedBall _ _))
    (h.1.1.comp_continuousOn (C.continuous.mono hs)) hna
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hqr.trans_ne hr.ne')
  have hL := axis_unit hq hv (affine_tangent hv hl h1 C hr hr' q M hlower hside)
  have hK := axis_unit hq hw (affine_tangent hw hk h2 C hr hr' q M hlower hside)
  rcases hL with he | he <;> rcases hK with hf | hf <;> simp [he, hf]

/-- Two open affine chords sharing a nonaffine point coincide throughout.
In particular distinct open creases cannot cross in the disk. -/
theorem no_cross (A : Atlas D) {g u : D → ℝ} (h : A.Greatest g u)
    {x y : D} {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {L : A.Line x v} {K : A.Line y w} (hl : A.AlongAffine u L) (hk : A.AlongAffine u K)
    {z : D} (hz : ¬ A.AffineAt u z)
    (h1 : z ∈ L.move '' Ioo L.lo L.hi) (h2 : z ∈ K.move '' Ioo K.lo K.hi) :
    L.move '' Ioo L.lo L.hi = K.move '' Ioo K.lo K.hi :=
  Line.shared_chord (A.affine_directions h hv hw hl hk hz h1 h2) h1 h2

end GilbertPollak.Plane.Atlas
end
end

/-! ## AffineFace -/
section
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
end

/-! ## Subdivision -/
section
/-!
The convex envelope in an intrinsic atlas. First prove that the entire
nonaffine locus is a finite collection of disjoint open straight chords.
Then given a cut of the surface along those chords, construct the affine
pieces and produce the two line sweeps and the length bound.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

namespace Atlas
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- The region excluded from all open affine faces. -/
def singular (u : D → ℝ) : Set D := {x | A.inside x ∧ ¬ A.AffineAt u x}

def creases (u : D → ℝ) (M : Finset D) : Set (Set D) :=
  {S | ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo ∈ M ∧ L.move L.hi ∈ M ∧ S = L.move '' Set.Ioo L.lo L.hi ∧
    A.AlongAffine u L ∧ S ⊆ A.singular u}

theorem finite_creases (M : Finset D) (sector : A.FiniteSectors M) (u : D → ℝ) :
    (A.creases u M).Finite := by
  apply (A.finite_chords M sector).subset
  rintro S ⟨x,v,hv,L,hl,hr,he,_⟩
  exact ⟨x,v,hv,L,hl,hr,he⟩

theorem disjoint_creases {g u : D → ℝ} (h : A.Greatest g u) (M : Finset D) :
    (A.creases u M).PairwiseDisjoint id := by
  rintro S ⟨x,v,hv,L,_,_,rfl,hl,hs⟩ T ⟨y,w,hw,K,_,_,rfl,hk,_⟩ hne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  exact hne (A.no_cross h hv hw hl hk (hs hz).2 hz hz')

theorem all_creases [CompactSpace D] {g u : D → ℝ} (h : A.Greatest g u) (M : Finset D)
    (side : A.StraightSides g M) : ⋃₀ A.creases u M = A.singular u := by
  ext x
  constructor
  · rintro ⟨S,⟨_,_,_,_,_,_,_,_,hs⟩,hx⟩
    exact hs hx
  · rintro ⟨hi,ha⟩
    obtain ⟨v,hv,L,m,hl,hr,hf⟩ := A.marked_crease h M side x hi ha
    refine ⟨L.move '' Set.Ioo L.lo L.hi,
      ⟨x,v,hv,L,hl,hr,rfl,⟨m,fun t ht => (hf t ht).1⟩,?_⟩,0,L.bounds,L.origin⟩
    rintro z ⟨t,ht,rfl⟩
    exact ⟨L.interior t ht.1 ht.2,(hf t ht).2⟩

theorem envelope_chords [CompactSpace D] (M : Finset D)
    (radial : A.Radial) (sector : A.FiniteSectors M) {g : D → ℝ}
    (old : A.ConvexHeight g) (side : A.StraightSides g M) :
    ∃ (u : D → ℝ) (F : Set (Set D)), A.Greatest g u ∧ F.Finite ∧
      F ⊆ A.chordSets M ∧ F.PairwiseDisjoint id ∧ ⋃₀ F = A.singular u := by
  obtain ⟨u,h⟩ := A.greatest_exists radial old
  refine ⟨u,A.creases u M,h,A.finite_creases M sector u,?_,
    A.disjoint_creases h M,A.all_creases h M side⟩
  rintro S ⟨x,v,hv,L,hl,hr,he,_⟩
  exact ⟨x,v,hv,L,hl,hr,he⟩

end Atlas

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {V I : Type} {M : Finset D} {rim : Rim B M}

theorem Cut.planes_exist {u : D → ℝ} (h : A.Greatest B.old u)
    (J : Cut rim (A.singular u) V I) : Nonempty (J.Planes u) := by
  have H (f : V) : ∃ x y c : ℝ, (∀ z ∈ closure (J.cell f),
        u z = form R.u x y (A.dev z) + c) ∧
      ∀ j, J.G.exterior f j → x = (R.X j : ℝ) ∧ y = (R.Y j : ℝ) ∧
        ∀ z, B.gap j z → B.old z = form R.u x y (A.dev z) + c := by
    by_cases ext : ∃ i, J.G.exterior f i
    · obtain ⟨i,hi⟩ := ext
      obtain ⟨c,hc⟩ := B.old_affine i
      obtain ⟨_,empty,only⟩ := J.outer f i hi
      refine ⟨R.X i,R.Y i,c,by simp [empty],?_⟩
      intro j hj
      have eq := only j (J.outer f j hj).1
      subst j
      exact ⟨rfl,rfl,hc⟩
    · have ha : ∀ z ∈ J.cell f, A.AffineAt u z := by
        intro z hz
        by_contra hn
        exact J.avoids f z hz ⟨J.inward f z hz,hn⟩
      obtain ⟨x,y,c,hc⟩ := A.affine_face h.1.1 R.hu _ (J.op f) (J.connected f) (J.inward f) ha
      exact ⟨x,y,c,hc,fun j hj => (ext ⟨j,hj⟩).elim⟩
  choose x y c prop using H
  exact ⟨⟨x,y,c,fun f => (prop f).1,fun f => (prop f).2⟩⟩

/-- A purely geometric cutting property. It is required for every finite
family of pairwise disjoint open marked chords. No height function occurs
in this property. -/
def Rim.Cutting (rim : Rim B M) : Prop :=
  ∀ F : Set (Set D), F.Finite → F ⊆ A.chordSets M → F.PairwiseDisjoint id →
    ∃ V I : Type, Nonempty (Cut rim (⋃₀ F) V I)

/-- Physical surface facts used by the proof. -/
structure Capped (R : Reciprocal a b P l) (A : Atlas D) where
  banks : Banks R A
  marks : Finset D
  rim : Rim banks marks
  sectors : banks.Sectors
  radial : A.Radial
  finite : A.FiniteSectors marks
  sides : A.StraightSides banks.old marks
  cutting : rim.Cutting

theorem Capped.data [CompactSpace D] (C : Capped R A) :
    HasPhysicalData (insert a P) R := by
  obtain ⟨u,F,h,fin,sub,disj,he⟩ := A.envelope_chords C.marks C.radial C.finite
    C.banks.old_convex C.sides
  obtain ⟨V,I,⟨J⟩⟩ := C.cutting F fin sub disj
  rw [he] at J
  obtain ⟨planes⟩ := Cut.planes_exist h J
  exact planes.data h C.sectors

theorem Capped.bound [CompactSpace D] (C : Capped R A) :
    rho * mst (insert a P) ≤ l :=
  of_physical_data R C.data

end GilbertPollak.Plane
end
end

/-! ## GP -/
section
/-!
This reduction uses a geometric hypothesis, with no assumption about
the outcome of rounding. Later files construct the required surface
for embedded minimizing layouts. See Inequality.lean for the result.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- The existence statement for the physical surface in sections 2 and 4.
The atlas, gap closures and boundary marks must admit cutting along any
finite family of pairwise disjoint open marked chords. -/
def HasCap (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : MetricSpace D) (_ : CompactSpace D) (A : Atlas D), Nonempty (Capped R A)

theorem bound_of_cap (R : Reciprocal a b P l) (h : HasCap R) :
    rho * mst (insert a P) ≤ l := by
  obtain ⟨D,md,cd,A,⟨C⟩⟩ := h
  exact C.bound

/-- Only minimizing, indecomposable terminal sets of size at least four
need a disk. One choice of root and reciprocal layout suffices. -/
def CapExistence : Prop :=
  ∀ T : Finset ℂ, Indecomposable T → 3 < T.card →
    ∃ (a : ℂ) (_ : a ∈ T) (b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)), HasCap R

/-- The reduction with Euclidean lengths, and the sole geometric
hypothesis displayed as an explicit argument. -/
theorem gilbert_pollak_of_caps (caps : CapExistence) (T : Finset ℂ) :
    (Real.sqrt 3 / 2) * mst T ≤ steiner T := by
  suffices Conjecture from this T
  apply full_reduction
  intro P _ _ h _ _ _
  by_cases small : P.card ≤ 3
  · exact steiner_ratio_card_le_three P small
  obtain ⟨a,ha,b,R,hR⟩ := caps P h (by omega)
  have H := bound_of_cap R hR
  rwa [insert_erase ha] at H

/-- A sufficient hypothesis with a minimizing tree
and reciprocal layout already constructed on the Lean side. -/
def CompleteLayouts : Prop :=
  ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T → a ∈ T → 3 < T.card →
    ∀ R : Reciprocal a b (T.erase a) (steiner T), HasCap R

theorem caps_of_layouts (complete : CompleteLayouts) : CapExistence := by
  intro T prime many
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,t⟩ := full_minimum prime ha (by omega)
  obtain ⟨R⟩ := t.reciprocal
  exact ⟨a,ha,b,R,complete T a b prime ha many R⟩

theorem gilbert_pollak_of_layouts (complete : CompleteLayouts) (T : Finset ℂ) :
    (Real.sqrt 3 / 2) * mst T ≤ steiner T :=
  gilbert_pollak_of_caps (caps_of_layouts complete) T

/-- No disk hypothesis is required to establish this necessary
condition on any counterexample. -/
theorem counterexample_requires_uncappable_layout (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧ ¬ HasCap R := by
  obtain ⟨T,a,b,prime,ha,hm,t,fail,_⟩ := obstruction h
  obtain ⟨R⟩ := t.reciprocal
  refine ⟨T,a,b,R,prime,ha,hm,fail,?_⟩
  intro hc
  have H := bound_of_cap R hc
  rw [insert_erase ha] at H
  exact fail.not_ge H

end GilbertPollak.Plane
end
end
