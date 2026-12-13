import Crease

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

#print axioms GilbertPollak.Plane.Atlas.Line.shared_chord
#print axioms GilbertPollak.Plane.Atlas.affine_directions
#print axioms GilbertPollak.Plane.Atlas.no_cross
