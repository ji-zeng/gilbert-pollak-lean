module

public import GPProof.Contours

/-!
# Local models, glued sheets and identification
-/

@[expose] public section

/-! ## LocalModel -/
section
/-!
Turning topological planar coordinate patches into metric charts.
We assume the metric makes convex inverse branches distance preserving.
The radii of the new charts may shrink.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Set Metric
open scoped Topology

structure Patch {D : Type} [TopologicalSpace D] (p : D → ℂ) (x : D) (K : Set ℂ) where
  r : ℝ
  pos : 0 < r
  lift : ℂ → D
  center : lift 0 = x
  cont : ContinuousOn lift (ball (0 : ℂ) r ∩ K)
  dev : ∀ z ∈ ball (0 : ℂ) r ∩ K, p (lift z) = p x + z
  around : lift '' (ball (0 : ℂ) r ∩ K) ∈ 𝓝 x

def PlaneCharts {D : Type} [TopologicalSpace D] (p : D → ℂ) (inside : D → Prop) : Prop :=
  ∀ x, inside x → ∃ C : Patch p x univ, ∀ z ∈ ball (0 : ℂ) C.r, inside (C.lift z)

def HalfCharts {D : Type} [TopologicalSpace D] (p : D → ℂ) (inside : D → Prop)
    (a b x : D) : Prop :=
  ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : Patch p x {z | 0 ≤ N z}),
    ∀ z ∈ halfDisk N C.r, (inside (C.lift z) ↔ 0 < N z) ∧
      (0 < N z → 0 < wedge (p b - p a) (p (C.lift z) - p a))

variable {D : Type} [MetricSpace D] {p : D → ℂ} {inside : D → Prop}
  {K : Set ℂ} {a b x : D}

def Preserves (p : D → ℂ) : Prop :=
  ∀ I : Set ℂ, Convex ℝ I → ∀ f : ℂ → D, ContinuousOn f I →
    (∀ z ∈ I, p (f z) = z) → ∀ z ∈ I, ∀ w ∈ I, dist (f z) (f w) = dist z w

namespace Patch
variable (C : Patch p x K)

theorem isometry (h : Preserves p) (cv : Convex ℝ K) :
    ∀ z ∈ ball (0 : ℂ) C.r ∩ K, ∀ w ∈ ball (0 : ℂ) C.r ∩ K,
      dist (C.lift z) (C.lift w) = dist z w := by
  let T := ball (0 : ℂ) C.r ∩ K
  let I := {z | z - p x ∈ T}
  have hI : Convex ℝ I := by
    intro z hz w hw s t hs ht he
    change s • z + t • w - p x ∈ T
    rw [show s • z + t • w - p x = s • (z - p x) + t • (w - p x) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
    exact ((convex_ball _ _).inter cv) hz hw hs ht he
  let f := fun z => C.lift (z - p x)
  have hc : ContinuousOn f I :=
    C.cont.comp (continuous_id.sub continuous_const).continuousOn (fun _ hz => hz)
  have hd : ∀ z ∈ I, p (f z) = z := by
    intro z hz
    unfold f
    rw [C.dev _ hz,add_sub_cancel]
  intro z hz w hw
  have he := h I hI f hc hd (p x + z) (by simpa [I,T] using hz) (p x + w)
    (by simpa [I,T] using hw)
  simpa only [f,add_sub_cancel_left,dist_add_left] using he

theorem shrink (h : Preserves p) (cv : Convex ℝ K) (zero : 0 ∈ K) :
    ∃ r > 0, r ≤ C.r ∧ C.lift '' (ball (0 : ℂ) r ∩ K) = ball x r := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp C.around
  let r := min d C.r
  have hr : r ≤ C.r := min_le_right _ _
  have iso (z : ℂ) (hz : z ∈ ball (0 : ℂ) C.r ∩ K) :
      dist (C.lift z) x = dist z 0 := by
    simpa only [C.center] using C.isometry h cv z hz 0 ⟨mem_ball_self C.pos,zero⟩
  refine ⟨r,lt_min hd C.pos,hr,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball,iso _ ⟨ball_subset_ball hr hz.1,hz.2⟩]
    exact hz.1
  intro hy
  obtain ⟨z,hz,rfl⟩ := hsub (ball_subset_ball (min_le_left _ _) hy)
  rw [mem_ball,iso _ hz] at hy
  exact ⟨z,⟨hy,hz.2⟩,rfl⟩

end Patch

def PlaneCharts.atlas (hc : PlaneCharts p inside) (hp : Continuous p) (h : Preserves p) :
    Atlas D where
  inside := inside
  dev := p
  continuous := hp
  chart := by
    intro x hx
    obtain ⟨C,hC⟩ := hc x hx
    obtain ⟨r,hr,hr',he⟩ := C.shrink h convex_univ (mem_univ _)
    have sub : ball (0 : ℂ) r ∩ univ ⊆ ball (0 : ℂ) C.r ∩ univ :=
      fun _ hz => ⟨ball_subset_ball hr' hz.1,hz.2⟩
    refine ⟨r,hr,?_,?_,?_⟩
    · rw [← he]
      rintro _ ⟨z,hz,rfl⟩
      exact hC z (sub hz).1
    · rw [← he]
      rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
      rw [C.dev _ (sub hz),C.dev _ (sub hw),C.isometry h convex_univ _ (sub hz) _ (sub hw),
        dist_add_left]
    · intro w hw
      have hw' : w - p x ∈ ball (0 : ℂ) r ∩ univ := by
        exact ⟨by rwa [mem_ball,dist_zero_right,← dist_eq_norm],mem_univ _⟩
      rw [← he]
      exact ⟨_,mem_image_of_mem C.lift hw',by rw [C.dev _ (sub hw'),add_sub_cancel]⟩

theorem HalfCharts.collar {A : Atlas D} (h : Preserves A.dev)
    (hc : HalfCharts A.dev A.inside a b x) :
    ∃ r > 0, (∃ C : A.SideChart x, C.r = r) ∧
      ∀ y ∈ ball x r, A.inside y → A.LeftAt a b y := by
  obtain ⟨N,hn,C,hC⟩ := hc
  have cv := convex_halfSpace_ge N.toLinearMap.isLinear 0
  obtain ⟨r,hr,hr',he⟩ := C.shrink h cv (by simp)
  have sub : halfDisk N r ⊆ halfDisk N C.r :=
    fun _ hz => ⟨ball_subset_ball hr' hz.1,hz.2⟩
  refine ⟨r,hr,⟨⟨r,hr,N,hn,C.lift,fun z hz w hw => C.isometry h cv _ (sub hz) _ (sub hw),
    fun z hz => C.dev z (sub hz),fun z hz => (hC z (sub hz)).1,he⟩,rfl⟩,?_⟩
  rw [← he]
  rintro _ ⟨z,hz,rfl⟩ hi
  exact (hC z (sub hz)).2 ((hC z (sub hz)).1.mp hi)

end GilbertPollak.Plane
end
end

/-! ## Polar -/
section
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
end
end

/-! ## TopModel -/
section
/-!
Topology-only realization data. A gap is a union of finitely many
compact tiles, each having an injective development onto a convex
set. The chart and incidence conditions are local. This file converts
such data to a capped layout once a compatible metric has been chosen.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Topology Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}

/-- Ordinary sides of the boundary, with the inward half-plane on the left. -/
structure TopSide {D : Type} [TopologicalSpace D] (p : D → ℂ) (inside : D → Prop)
    (a b : D) where
  pts : Set D
  connected : IsConnected pts
  ends : a ∈ closure pts ∧ b ∈ closure pts
  disjoint : ∀ z ∈ pts, ¬ inside z
  collar : ∀ z ∈ pts, HalfCharts p inside a b z

structure TopModel (R : Reciprocal a b P l) (D : Type) [TopologicalSpace D] where
  p : D → ℂ
  continuous : Continuous p
  inside : D → Prop
  charts : PlaneCharts p inside
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i, IsClosed {x | gap i x}
  tiles : Set (Set D)
  fin : tiles.Finite
  cover : ∀ x, ∃ T ∈ tiles, x ∈ T
  tile : ∀ T ∈ tiles, IsCompact T ∧ Set.InjOn p T ∧ Convex ℝ (p '' T) ∧
    ∃ i, ∀ x ∈ T, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ p x = c + t • ray c d) ∧
      (inside x → ∀ᶠ y in 𝓝 x,
        (gap i y → wedge (ray c d) (p y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (p y - c)))
  M : Finset D
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, TopSide p inside (start w) (stop w)
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i) (original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  polar : ∀ m : ↥M, Polar p inside m (side (start.symm m)).pts (side (stop.symm m)).pts

variable {R : Reciprocal a b P l} [MetricSpace D]
namespace TopModel
variable (H : TopModel R D) (h : Preserves H.p)
  (hray : ∀ (r : ℝ), 0 < r → ∀ f : ℝ → D, ContinuousOn f (Set.Icc 0 r) →
    ∀ v : ℂ, ‖v‖ = 1 → (∀ t ∈ Set.Icc 0 r, H.p (f t) = H.p (f 0) + t • v) →
      dist (f r) (f 0) = r)

def atlas (h : Preserves H.p) : Atlas D := H.charts.atlas H.continuous h

def banks : Banks R (H.atlas h) where
  gap := H.gap
  finite := H.finite
  closed := H.closed
  cover := by
    intro x
    obtain ⟨T,ht,hx⟩ := H.cover x
    obtain ⟨i,hi⟩ := (H.tile T ht).2.2.2
    exact ⟨i,hi x hx⟩
  meet := H.meet
  contact := by
    intro i j x he hi hj
    obtain ⟨c,d,F,Q,r,L,ht,hn⟩ := H.contact i j x he hi hj
    exact ⟨c,d,F,Q,r,L,ht,fun hx => Metric.eventually_nhds_iff.mp (hn hx)⟩

def rim : Rim (H.banks h) H.M :=
  ⟨H.boundary,H.terminal,H.original,H.sites⟩

def arc (w : ↥H.M) : (H.atlas h).Arc (H.start w) (H.stop w) where
  side := (H.side w).pts
  connected := (H.side w).connected
  ends := (H.side w).ends
  disjoint := (H.side w).disjoint
  collar := fun z hz => HalfCharts.collar (A := H.atlas h) h ((H.side w).collar z hz)

include hray in
theorem perimeter : Nonempty (Perimeter (H.rim h) (↥H.M)) :=
  ⟨⟨H.start,H.stop,H.arc h,H.unmarked,H.outer,H.label,H.unique,H.walk,
    fun m => Polar.corner (H.atlas h) (H.polar m) hray⟩⟩

theorem tiled : (H.banks h).Tiled := ⟨H.tiles,H.fin,H.cover,H.tile⟩

include h hray in
theorem cap (hc : IsPreconnected {x | H.inside x}) (lift : CircleLift {x | H.inside x}) :
    HasCap R := by
  obtain ⟨per⟩ := H.perimeter h hray
  have rad : (H.atlas h).Radial := by
    intro x hx
    by_cases hm : x ∈ H.M
    · exact Polar.radial _ (H.polar ⟨x,hm⟩) hray
    obtain ⟨C,_⟩ := per.sides.side x hx hm
    obtain ⟨r, hr, F, _, hcov⟩ := C.sectorCover
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    let d := min δ (r / 2)
    have hd : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨d,lt_min hδ (half_pos hr),?_⟩
    intro y hi hy
    have hball : y ∈ Metric.ball x δ := hy.trans_le (min_le_left _ _)
    obtain ⟨S, _, hS⟩ := Set.mem_iUnion₂.mp (hsub hball)
    exact S.radial_segment hx hd hS hi
  exact ⟨D,_,(H.tiled h).compactSpace,H.atlas h,⟨⟨H.banks h,H.M,H.rim h,
    (H.tiled h).sectors,rad,(H.tiled h).finiteSectors H.M,per.sides,
    (per.ofLift hc lift).cutting⟩⟩⟩

end TopModel
end GilbertPollak.Plane

namespace GilbertPollak.Plane
open Set Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- Every boundary point is approached by interior points along a ray,
either in a polar sector at a mark or in a half-disk on a side. -/
theorem TopModel.connected {D : Type} [TopologicalSpace D] {R : Reciprocal a b P l}
    (H : TopModel R D) (hc : IsConnected {x | H.inside x}) : ConnectedSpace D := by
  have hd : closure {x | H.inside x} = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hi : H.inside x
    · exact subset_closure hi
    by_cases hm : x ∈ H.M
    · let C := H.polar ⟨x, hm⟩
      have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have ht' := Ioo_subset_Icc_self ht
      have hc0 : C.f 0 (1 / 2) = x := C.center _ ht'
      have h0 : (0 : ℝ) ∈ closure (Ioc 0 C.r) := by
        rw [closure_Ioc C.pos.ne]
        exact ⟨le_rfl, C.pos.le⟩
      rw [← hc0]
      exact ((C.ray _ ht' 0 ⟨le_rfl, C.pos.le⟩).mono Ioc_subset_Icc_self).mem_closure
        h0 (fun s hs => C.inward s hs _ ht)
    obtain ⟨w, hw⟩ := H.outer x hi hm
    obtain ⟨N, hn, C, hC⟩ := (H.side w).collar x hw
    have hv : ∃ v, 0 < N v := by
      by_contra! h
      apply hn
      ext v
      exact le_antisymm (h v) (by simpa using h (-v))
    obtain ⟨v, hv⟩ := hv
    have h0 : (0 : ℂ) ∈ closure {z | 0 < N z} := by
      have ht : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
      have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      have hpos : MapsTo (fun t : ℝ => t • v) (Ioi 0) {z | 0 < N z} := by
        intro t ht
        change 0 < N (t • v)
        rw [map_smul, smul_eq_mul]
        exact mul_pos ht hv
      simpa only [zero_smul] using hpos.closure_of_continuousOn hline.continuousOn ht
    have hz : (0 : ℂ) ∈ closure (ball 0 C.r ∩ {z | 0 < N z}) :=
      isOpen_ball.inter_closure ⟨mem_ball_self C.pos, h0⟩
    have hsub : ball (0 : ℂ) C.r ∩ {z | 0 < N z} ⊆ Atlas.halfDisk N C.r :=
      fun z hz => ⟨hz.1, (show 0 < N z from hz.2).le⟩
    rw [← C.center]
    exact ((C.cont 0 ⟨mem_ball_self C.pos, (map_zero N).ge⟩).mono hsub).mem_closure hz
      (fun z hz => (hC z (hsub hz)).1.mpr hz.2)
  exact connectedSpace_iff_univ.mpr (hd ▸ hc.closure)

end GilbertPollak.Plane
end
end

/-! ## SheetMetric -/
section
/-!
A compatible metric on a finite union of compact convex sheets.

The distance between two points is the infimum of upper bounds on
the developed diameters of preconnected sets joining the points.
Taking unions gives the triangle inequality. Every lifted straight
segment is isometric for this distance, even across several sheets.

For compatibility with the topology, the finite union of all tiles
through a point is a compact neighborhood in which no other point
develops to the center. This separates small joining sets from the
outside, without requiring the development to be globally injective.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric

namespace Sheet
variable {D : Type} [TopologicalSpace D] (p : D → ℂ)

private def bounds (x y : D) : Set ℝ :=
  {r | ∃ S : Set D, IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧
    ∀ a ∈ S, ∀ b ∈ S, dist (p a) (p b) ≤ r}

private def width (x y : D) : ℝ := sInf (bounds p x y)

private theorem bounded_below (x y : D) : BddBelow (bounds p x y) := by
  refine ⟨dist (p x) (p y), ?_⟩
  rintro r ⟨S, _, hx, hy, h⟩
  exact h x hx y hy

private theorem reverse_width (x y : D) : width p x y = width p y x := by
  have he : bounds p x y = bounds p y x := by
    ext r
    constructor <;> rintro ⟨S, hp, hx, hy, hb⟩ <;> exact ⟨S, hp, hy, hx, hb⟩
  unfold width
  rw [he]

private theorem combine {x y z : D} {r s : ℝ}
    (hr : r ∈ bounds p x y) (hs : s ∈ bounds p y z) : r + s ∈ bounds p x z := by
  obtain ⟨S, hc, hx, hy, hS⟩ := hr
  obtain ⟨T, hd, hy', hz, hT⟩ := hs
  have hr₀ := dist_nonneg.trans (hS x hx y hy)
  have hs₀ := dist_nonneg.trans (hT y hy' z hz)
  refine ⟨S ∪ T, hc.union y hy hy' hd, .inl hx, .inr hz, ?_⟩
  rintro a (ha | ha) b (hb | hb)
  · exact (hS a ha b hb).trans (le_add_of_nonneg_right hs₀)
  · exact (dist_triangle _ (p y) _).trans (add_le_add (hS a ha y hy) (hT y hy' b hb))
  · rw [dist_comm]
    exact (dist_triangle _ (p y) _).trans (add_le_add (hS b hb y hy) (hT y hy' a ha))
  · exact (hT a ha b hb).trans (le_add_of_nonneg_left hr₀)

private theorem segment_control {z w a b : ℂ}
    (ha : a ∈ segment ℝ z w) (hb : b ∈ segment ℝ z w) :
    dist a b ≤ dist z w := by
  let r := dist z w
  have h₁ : b ∈ closedBall z r :=
    (convex_closedBall z r).segment_subset (mem_closedBall_self dist_nonneg)
      (mem_closedBall.mpr (dist_comm w z).le) hb
  have h₂ : b ∈ closedBall w r :=
    (convex_closedBall w r).segment_subset (mem_closedBall.mpr le_rfl)
      (mem_closedBall_self dist_nonneg) hb
  have hz : z ∈ closedBall b r := mem_closedBall.mpr ((dist_comm _ _).trans_le h₁)
  have hw : w ∈ closedBall b r := mem_closedBall.mpr ((dist_comm _ _).trans_le h₂)
  exact mem_closedBall.mp ((convex_closedBall b r).segment_subset hz hw ha)

private theorem upper {x y : D} {S : Set D} (hc : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S) (hseg : ∀ a ∈ S, p a ∈ segment ℝ (p x) (p y)) :
    width p x y ≤ dist (p x) (p y) := by
  apply csInf_le (bounded_below p x y)
  exact ⟨S, hc, hx, hy, fun a ha b hb => segment_control (hseg a ha) (hseg b hb)⟩

/-- In a compact tile the development is a closed embedding. The
inverse image in the tile of the straight segment is preconnected. -/
private theorem tile_upper (hp : Continuous p) {T : Set D} (ht : IsCompact T)
    (hi : InjOn p T) (hv : Convex ℝ (p '' T)) {x y : D} (hx : x ∈ T) (hy : y ∈ T) :
    width p x y ≤ dist (p x) (p y) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ht
  let q : T → ℂ := fun a => p a.val
  have hq : Continuous q := hp.comp continuous_subtype_val
  have hqi : Function.Injective q := fun a b he => Subtype.ext (hi a.property b.property he)
  let I := segment ℝ (p x) (p y)
  have hsub : I ⊆ range q := by
    intro z hz
    obtain ⟨a, ha, he⟩ :=
      hv.segment_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hz
    exact ⟨⟨a, ha⟩, he⟩
  have hpc : IsPreconnected (q ⁻¹' I) :=
    (convex_segment _ _).isPreconnected.preimage_of_isClosedMap hqi hq.isClosedMap hsub
  apply upper p (hpc.image Subtype.val continuous_subtype_val.continuousOn)
    ⟨⟨x, hx⟩, left_mem_segment ℝ _ _, rfl⟩ ⟨⟨y, hy⟩, right_mem_segment ℝ _ _, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ha

variable [CompactSpace D] [ConnectedSpace D]

private theorem available (hp : Continuous p) (x y : D) : (bounds p x y).Nonempty := by
  have hb := (isCompact_univ.image hp).isBounded
  refine ⟨Metric.diam (p '' univ), univ, isPreconnected_univ, mem_univ _, mem_univ _, ?_⟩
  intro a ha b hb'
  exact dist_le_diam_of_mem hb (mem_image_of_mem p ha) (mem_image_of_mem p hb')

private theorem lower (hp : Continuous p) (x y : D) : dist (p x) (p y) ≤ width p x y := by
  apply le_csInf (available p hp x y)
  rintro r ⟨S, _, hx, hy, h⟩
  exact h x hx y hy

private theorem width_self (hp : Continuous p) (x : D) : width p x x = 0 := by
  apply le_antisymm
  · apply csInf_le (bounded_below p x x)
    refine ⟨{x}, isPreconnected_singleton, rfl, rfl, ?_⟩
    rintro a rfl b rfl
    exact (dist_self _).le
  · exact dist_nonneg.trans (lower p hp x x)

private theorem triangle (hp : Continuous p) (x y z : D) :
    width p x z ≤ width p x y + width p y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (available p hp x y)
  intro r hr
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (available p hp y z)
  intro s hs
  rw [sub_le_iff_le_add']
  exact csInf_le (bounded_below p x z) (combine p hr hs)

private theorem straight (hp : Continuous p) (I : Set ℂ) (hc : Convex ℝ I)
    (f : ℂ → D) (hf : ContinuousOn f I) (he : ∀ z ∈ I, p (f z) = z)
    (z : ℂ) (hz : z ∈ I) (w : ℂ) (hw : w ∈ I) : width p (f z) (f w) = dist z w := by
  have hs := hc.segment_subset hz hw
  have hi := (convex_segment z w).isPreconnected.image f (hf.mono hs)
  have h := upper p hi (mem_image_of_mem _ (left_mem_segment ℝ _ _))
    (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  rw [he z hz, he w hw] at h
  apply le_antisymm (h ?_)
  · simpa only [he z hz, he w hw] using lower p hp (f z) (f w)
  · rintro _ ⟨a, ha, rfl⟩
    rwa [he a (hs ha)]

variable [T2Space D]

omit [CompactSpace D] [ConnectedSpace D] in
/-- Every point has a compact neighborhood in which each point shares
at least one tile with the center. The other tiles have closed union. -/
private theorem tile_star (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T) (hc : ∀ T ∈ F, IsCompact T) (x : D) :
    ∃ C : Set D, IsCompact C ∧ x ∈ interior C ∧
      ∀ y ∈ C, ∃ T ∈ F, x ∈ T ∧ y ∈ T := by
  let C := ⋃₀ {T ∈ F | x ∈ T}
  let B := ⋃₀ {T ∈ F | x ∉ T}
  have hC : IsCompact C :=
    (hf.sep (fun T => x ∈ T)).isCompact_sUnion (fun T h => hc T h.1)
  have hB : IsCompact B :=
    (hf.sep (fun T => x ∉ T)).isCompact_sUnion (fun T h => hc T h.1)
  have hx : x ∈ Bᶜ := by
    rintro ⟨T, ⟨_, h⟩, ht⟩
    exact h ht
  have hsub : Bᶜ ⊆ C := by
    intro y hy
    obtain ⟨T, ht, hyt⟩ := covers y
    have hxt : x ∈ T := by
      by_contra hn
      exact hy ⟨T, ⟨ht, hn⟩, hyt⟩
    exact ⟨T, ⟨ht, hxt⟩, hyt⟩
  refine ⟨C, hC, interior_maximal hsub hB.isClosed.isOpen_compl hx, ?_⟩
  rintro y ⟨T, ⟨ht, hxt⟩, hyt⟩
  exact ⟨T, ht, hxt, hyt⟩

/-- Small developed diameter forces the entire joining set to remain
in a prescribed neighborhood. Conversely, points near the center can
be joined to it by a segment in one of the incident tiles. -/
private theorem topology (hp : Continuous p) (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T)
    (tiles : ∀ T ∈ F, IsCompact T ∧ InjOn p T ∧ Convex ℝ (p '' T)) (s : Set D) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, width p x y < ε → y ∈ s := by
  have star := tile_star F hf covers (fun T h => (tiles T h).1)
  constructor
  · intro hs x hx
    obtain ⟨C, hc, hxc, htiles⟩ := star x
    let V := interior C ∩ s
    have hv : IsOpen V := isOpen_interior.inter hs
    have hxv : x ∈ V := ⟨hxc, hx⟩
    have hclosed : IsClosed (p '' (C ∩ Vᶜ)) :=
      ((hc.inter_right hv.isClosed_compl).image hp).isClosed
    have hmiss : p x ∈ (p '' (C ∩ Vᶜ))ᶜ := by
      rintro ⟨y, ⟨hyc, hyv⟩, he⟩
      obtain ⟨T, ht, hxt, hyt⟩ := htiles y hyc
      have heq : y = x := (tiles T ht).2.1 hyt hxt he
      exact hyv (heq.symm ▸ hxv)
    obtain ⟨ε, hε, hsmall⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (p x) hmiss
    refine ⟨ε, hε, ?_⟩
    intro y hy
    obtain ⟨r, ⟨S, hpc, hxS, hyS, hb⟩, hr⟩ :=
      exists_lt_of_csInf_lt (available p hp x y) hy
    have hpart : S ⊆ V ∪ Cᶜ := by
      intro z hz
      by_cases hzv : z ∈ V
      · exact .inl hzv
      refine .inr ?_
      intro hzc
      have hm : p z ∈ ball (p x) ε := (hb z hz x hxS).trans_lt hr
      exact hsmall hm ⟨z, ⟨hzc, hzv⟩, rfl⟩
    have hd : Disjoint V Cᶜ := disjoint_left.mpr fun _ h h' => h' (interior_subset h.1)
    have stay := hpc.subset_left_of_subset_union hv hc.isClosed.isOpen_compl hd hpart
      ⟨x, hxS, hxv⟩
    exact (stay hyS).2
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨C, _, hxc, htiles⟩ := star x
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    have near : IsOpen (interior C ∩ p ⁻¹' ball (p x) ε) :=
      isOpen_interior.inter (isOpen_ball.preimage hp)
    refine Filter.mem_of_superset (near.mem_nhds ⟨hxc, mem_ball_self hε⟩) ?_
    intro y hy
    obtain ⟨T, ht, hxt, hyt⟩ := htiles y (interior_subset hy.1)
    obtain ⟨hc, hi, hv⟩ := tiles T ht
    apply hsub
    have hdist : dist (p y) (p x) < ε := hy.2
    rw [dist_comm] at hdist
    exact (tile_upper p hp hc hi hv hxt hyt).trans_lt hdist

end Sheet

/-- A finite compact convex tile cover of a connected Hausdorff space
gives a compatible metric which is noncontracting relative to the
development and isometric on every continuous lift of a convex set. -/
theorem sheet_metric {D : Type} [t : TopologicalSpace D] [T2Space D] [ConnectedSpace D]
    (p : D → ℂ) (hp : Continuous p) (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T)
    (tiles : ∀ T ∈ F, IsCompact T ∧ InjOn p T ∧ Convex ℝ (p '' T)) :
    ∃ m : MetricSpace D, m.toUniformSpace.toTopologicalSpace = t ∧
      (letI := m
       (∀ x y, dist (p x) (p y) ≤ dist x y) ∧
       ∀ I : Set ℂ, Convex ℝ I → ∀ f : ℂ → D, ContinuousOn f I →
         (∀ z ∈ I, p (f z) = z) → ∀ z ∈ I, ∀ w ∈ I, dist (f z) (f w) = dist z w) := by
  have hcompact : IsCompact (univ : Set D) := by
    have he : ⋃₀ F = univ := eq_univ_of_forall (fun x => covers x)
    rw [← he]
    exact hf.isCompact_sUnion (fun T h => (tiles T h).1)
  let _ : CompactSpace D := isCompact_univ_iff.mp hcompact
  have hop := Sheet.topology p hp F hf covers tiles
  have separate (x y : D) (he : Sheet.width p x y = 0) : x = y := by
    by_contra hn
    have hx : x ∈ ({y} : Set D)ᶜ := hn
    obtain ⟨ε, hε, hball⟩ := (hop _).mp isClosed_singleton.isOpen_compl x hx
    exact (hball y (he.trans_lt hε)) rfl
  let m := MetricSpace.ofDistTopology (Sheet.width p) (Sheet.width_self p hp)
    (Sheet.reverse_width p) (Sheet.triangle p hp) hop separate
  exact ⟨m, rfl, Sheet.lower p hp, Sheet.straight p hp⟩

/-- The lift property of the constructed metric also gives the
intrinsic radius of a straight unit-speed ray given in real parameters. -/
theorem sheet_ray {D : Type} [MetricSpace D] (p : D → ℂ)
    (straight : ∀ I : Set ℂ, Convex ℝ I → ∀ f : ℂ → D, ContinuousOn f I →
      (∀ z ∈ I, p (f z) = z) → ∀ z ∈ I, ∀ w ∈ I, dist (f z) (f w) = dist z w)
    (r : ℝ) (hr : 0 < r) (f : ℝ → D) (hf : ContinuousOn f (Icc 0 r))
    (v : ℂ) (hv : ‖v‖ = 1)
    (hs : ∀ t ∈ Icc 0 r, p (f t) = p (f 0) + t • v) :
    dist (f r) (f 0) = r := by
  let s (t : ℝ) := p (f 0) + t • v
  let q (z : ℂ) := dist z (p (f 0))
  let I := s '' Icc 0 r
  have hq (t : ℝ) (ht : t ∈ Icc 0 r) : q (s t) = t := by
    unfold q s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
  have hcv : Convex ℝ I := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • w, convex_Icc (0 : ℝ) r hu hw ha hb hab, ?_⟩
    unfold s
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
      smul_smul, smul_smul, ← add_smul, smul_eq_mul, smul_eq_mul]
  have hmaps : MapsTo q I (Icc 0 r) := by
    rintro _ ⟨t, ht, rfl⟩
    rwa [hq t ht]
  have hdev : ∀ z ∈ I, p ((f ∘ q) z) = z := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Function.comp_apply, hq t ht]
    exact hs t ht
  have hc : Continuous q := continuous_id.dist continuous_const
  have hr' : r ∈ Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, hr.le⟩
  have he := straight I hcv (f ∘ q) (hf.comp hc.continuousOn hmaps) hdev
    (s r) (mem_image_of_mem _ hr') (s 0) (mem_image_of_mem _ h₀)
  rw [Function.comp_apply, Function.comp_apply, hq r hr', hq 0 h₀,
    show s 0 = p (f 0) by simp [s]] at he
  exact he.trans (hq r hr')

end GilbertPollak.Plane
end
end

/-! ## Shell -/
section
/-!
A finite union of closed planar tiles assembled along connected
overlaps. Real lifts of a circle-valued map can be adjusted by a
constant at each joining step. Connectedness of the entire overlap
ensures that this one adjustment suffices.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set

/-- The development is required to embed each individual convex tile.
Different tiles may have overlapping images. -/
inductive Shell {X : Type} [TopologicalSpace X] (p : X → ℂ) : Set X → Prop
  | tile {U : Set X} (closed : IsClosed U) (cv : Convex ℝ (p '' U))
      (emb : Topology.IsEmbedding (fun x : U => p x)) (ne : U.Nonempty) : Shell p U
  | join {U V : Set X} (l : Shell p U) (r : Shell p V) (meet : IsConnected (U ∩ V)) :
      Shell p (U ∪ V)

namespace Shell
variable {X : Type} [TopologicalSpace X] {p : X → ℂ} {U V : Set X}

private def chart (emb : Topology.IsEmbedding (fun x : U => p x)) : U ≃ₜ (p '' U) :=
  emb.toHomeomorph.trans (Homeomorph.setCongr (by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩))

theorem closed (h : Shell p U) : IsClosed U := by
  induction h with
  | tile hc => exact hc
  | join _ _ _ hl hr => exact hl.union hr

theorem connected (h : Shell p U) : IsConnected U := by
  induction h with
  | @tile U _ cv emb ne =>
    let _ : ContractibleSpace U :=
      (chart emb).contractibleSpace_iff.mpr (cv.contractibleSpace (ne.image p))
    exact isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace U)
  | join _ _ meet hl hr => exact IsConnected.union meet.nonempty hl hr

/-- Pull a lift on the convex planar image back to the tile. The
extension outside the tile has no continuity requirement. -/
private theorem tile_lift (cv : Convex ℝ (p '' U))
    (emb : Topology.IsEmbedding (fun x : U => p x)) (ne : U.Nonempty)
    (f : X → AddCircle (1 : ℝ)) (hf : ContinuousOn f U) :
    ∃ g : X → ℝ, ContinuousOn g U ∧ ∀ x ∈ U, (g x : AddCircle (1 : ℝ)) = f x := by
  classical
  let e := chart emb
  let _ : ContractibleSpace (p '' U) := cv.contractibleSpace (ne.image p)
  let _ : LocallyPathConnectedSpace (p '' U) := cv.locallyPathConnectedSpace
  let F : (p '' U) → AddCircle (1 : ℝ) := U.domRestrict f ∘ e.symm
  have hc : Continuous F := hf.domRestrict.comp e.symm.continuous
  obtain ⟨G, hG, he⟩ := circle_lift F hc
  let g (x : X) := if hx : x ∈ U then G (e ⟨x, hx⟩) else 0
  have hg (x : U) : g x = G (e x) := by simp [g, x.property]
  refine ⟨g, ?_, ?_⟩
  · have heq : U.domRestrict g = G ∘ e := funext hg
    rw [continuousOn_iff_continuous_domRestrict, heq]
    exact hG.comp e.continuous
  · intro x hx
    change (g (⟨x, hx⟩ : U) : AddCircle (1 : ℝ)) = f x
    rw [hg, he]
    simp [F]

/-- Shift the lift on the second closed piece by the difference of the
two lifts at a point of the overlap. Its class modulo one is unchanged.
Uniqueness for coverings gives equality throughout the overlap. -/
private theorem glue (hu : IsClosed U) (hv : IsClosed V) (meet : IsConnected (U ∩ V))
    {f : X → AddCircle (1 : ℝ)} {g h : X → ℝ}
    (hg : ContinuousOn g U) (hh : ContinuousOn h V)
    (eg : ∀ x ∈ U, (g x : AddCircle (1 : ℝ)) = f x)
    (eh : ∀ x ∈ V, (h x : AddCircle (1 : ℝ)) = f x) :
    ∃ k : X → ℝ, ContinuousOn k (U ∪ V) ∧
      ∀ x ∈ U ∪ V, (k x : AddCircle (1 : ℝ)) = f x := by
  classical
  obtain ⟨a, ha⟩ := meet.nonempty
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H (x : X) := h x + (g a - h a)
  have hH : ContinuousOn H V := hh.add continuousOn_const
  have eH (x : X) (hx : x ∈ V) : q (H x) = f x := by
    unfold q H
    rw [AddCircle.coe_add, AddCircle.coe_sub, eh x hx, eg a ha.1, eh a ha.2,
      sub_self, add_zero]
  have same : EqOn g H (U ∩ V) := by
    refine cov.eqOn_of_comp_eqOn meet.isPreconnected (hg.mono inter_subset_left)
      (hH.mono inter_subset_right) ?_ ha ?_
    · intro x hx
      exact (eg x hx.1).trans (eH x hx.2).symm
    · simp [H]
  let k (x : X) := if x ∈ U then g x else H x
  have eu : EqOn k g U := fun x hx => by simp [k, hx]
  have ev : EqOn k H V := by
    intro x hx
    by_cases h : x ∈ U
    · exact (eu h).trans (same ⟨h, hx⟩)
    · simp [k, h]
  refine ⟨k, (hg.congr eu).union_of_isClosed (hH.congr ev) hu hv, ?_⟩
  rintro x (hx | hx)
  · rw [eu hx]
    exact eg x hx
  · rw [ev hx]
    exact eH x hx

theorem lift_on (h : Shell p U) (f : X → AddCircle (1 : ℝ)) (hf : ContinuousOn f U) :
    ∃ g : X → ℝ, ContinuousOn g U ∧ ∀ x ∈ U, (g x : AddCircle (1 : ℝ)) = f x := by
  induction h with
  | tile _ cv emb ne => exact tile_lift cv emb ne f hf
  | join l r meet hl hr =>
    obtain ⟨g, hg, eg⟩ := hl (hf.mono subset_union_left)
    obtain ⟨k, hk, ek⟩ := hr (hf.mono subset_union_right)
    exact glue l.closed r.closed meet hg hk eg ek

theorem lift (h : Shell p Set.univ) : CircleLift X := by
  intro f hf
  obtain ⟨g, hg, he⟩ := h.lift_on f hf.continuousOn
  exact ⟨g, continuousOn_univ.mp hg, fun x => he x (mem_univ _)⟩

end Shell
end GilbertPollak.Plane
end
end

/-! ## Fan -/
section
/-!
Angular subdivision in a triangulated cap. An incidence is recorded at
a bank slot, so a separate occurrence with the same developed coordinate
does not contribute a spurious triangle. At a positive bank turn, the
closed sectors of the incident triangles cover the ordinary convex
sector exactly, with disjoint open interiors.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

variable {a b c d z t : ℂ} {P : Finset ℂ} {S : Set ℂ} {L K : List ℂ}

def ClosedAngle (a b c x : ℂ) : Prop := 0 ≤ area a b x ∧ 0 ≤ area b c x

private theorem split_sector (turn : 0 < area a b c) (inside : InAngle a b c z) (x : ℂ) :
    ClosedAngle a b c x ↔ ClosedAngle a b z x ∨ ClosedAngle z b c x := by
  have det : area a b x * area b c z =
      area a b z * area b c x + area a b c * area z b x := by
    simp only [area, wedge, Complex.sub_re, Complex.sub_im]
    ring
  unfold ClosedAngle
  rw [reverse b z x, neg_nonneg]
  constructor
  · intro h
    rcases le_total (area z b x) 0 with h' | h'
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr ⟨h', h.2⟩
  · rintro (⟨ha,hz⟩ | ⟨hz,hc⟩)
    · refine ⟨ha, nonneg_of_mul_nonneg_right ?_ inside.1⟩
      linarith only [det, mul_nonneg ha inside.2.le, mul_nonpos_of_nonneg_of_nonpos turn.le hz]
    · refine ⟨nonneg_of_mul_nonneg_left ?_ inside.2, hc⟩
      rw [det]
      exact add_nonneg (mul_nonneg inside.1.le hc) (mul_nonneg turn.le hz)

/-- Triples are cyclically rotated to put the bank vertex in the middle.
The first triangle touches the incoming edge. Each cut adds one sector
along the incoming ray of the remaining fan. -/
inductive Fan : ℂ → ℂ → ℂ → List (ℂ × ℂ × ℂ) → Prop
  | whole {a b c : ℂ} (turn : 0 < area a b c) : Fan a b c [(a,b,c)]
  | cut {a b c z : ℂ} {F : List (ℂ × ℂ × ℂ)} (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Fan z b c F) : Fan a b c ((a,b,z)::F)

variable {F : List (ℂ × ℂ × ℂ)}

theorem Fan.positive (h : Fan a b c F) :
    ∀ q ∈ F, q.2.1 = b ∧ 0 < area q.1 q.2.1 q.2.2 := by
  induction h with
  | whole turn => simp [turn]
  | cut _ inside _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨rfl, inside.1⟩
    · exact ih q hq

theorem Fan.covers (h : Fan a b c F) (x : ℂ) :
    ClosedAngle a b c x ↔ ∃ q ∈ F, ClosedAngle q.1 q.2.1 q.2.2 x := by
  induction h with
  | whole => simp
  | cut turn inside _ ih =>
    rw [split_sector turn inside, ih]
    simp

theorem Fan.disjoint (h : Fan a b c F) :
    F.Pairwise (fun q r => ∀ x, InAngle q.1 q.2.1 q.2.2 x → ¬ InAngle r.1 r.2.1 r.2.2 x) := by
  induction h with
  | whole => simp
  | @cut a b c z F _ _ rest ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro q hq x hx hy
    have hw := (rest.covers x).mpr ⟨q, hq, hy.1.le, hy.2.le⟩
    have hpos : 0 < area b z x := hx.2
    rw [reverse b z x] at hpos
    exact (not_lt_of_ge hw.1) (neg_pos.mp hpos)

/-- A data-valued copy of the four gluing operations of Fill. We keep
the residual triangulation, including a possible final closed triangle. -/
inductive Triangulation (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → List ℂ → Type
  | triangle {a b c : ℂ} (turn : 0 < area a b c) :
      Triangulation P a b [c] c [c]
  | loop {a b c : ℂ} (turn : 0 < area a b c) :
      Triangulation P a b [c,a] a []
  | clip {a b c t : ℂ} {K L : List ℂ} (turn : 0 < area a b c)
      (rest : Triangulation P a c L t K) : Triangulation P a b (c::L) t K
  | insert {a b c z t : ℂ} {K L : List ℂ} (mark : z ∈ P) (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Triangulation P z b (c::L) t K) :
      Triangulation P a b (c::L) t (z::K)

theorem Fill.triangulation (h : Fill P a b L t K) : Nonempty (Triangulation P a b L t K) := by
  induction h with
  | triangle turn => exact ⟨.triangle turn⟩
  | loop turn => exact ⟨.loop turn⟩
  | clip turn _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨.clip turn T⟩
  | insert mark turn inside _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨.insert mark turn inside T⟩

theorem Triangulation.fill (T : Triangulation P a b L t K) : Fill P a b L t K := by
  induction T with
  | triangle turn => exact .triangle turn
  | loop turn => exact .loop turn
  | clip turn _ ih => exact .clip turn ih
  | insert mark turn inside _ ih => exact .insert mark turn inside ih

/-- Slot zero is b. A clip removes that slot, adding the clipped triangle
at both b and c. An insertion leaves the slots fixed and adds a triangle
only at b. In the closed case the last a is the initial vertex. -/
def Triangulation.incident {a b t : ℂ} {L K : List ℂ}
    (T : Triangulation P a b L t K) : ℕ → List (ℂ × ℂ × ℂ) :=
  match T with
  | @Triangulation.triangle _ a b c _ => fun
    | 0 => [(a,b,c)]
    | _+1 => []
  | @Triangulation.loop _ a b c _ => fun
    | 0 => [(a,b,c)]
    | 1 => [(b,c,a)]
    | _+2 => []
  | @Triangulation.clip _ a b c _ _ _ _ rest => fun
    | 0 => [(a,b,c)]
    | 1 => (b,c,a) :: rest.incident 0
    | n+2 => rest.incident (n+1)
  | @Triangulation.insert _ a b _ z _ _ _ _ _ _ rest => fun
    | 0 => (a,b,z) :: rest.incident 0
    | n+1 => rest.incident (n+1)

/-- Strict positive turns at every internal vertex of a bank. -/
def BankTurns : ℂ → ℂ → List ℂ → Prop
  | _, _, [] => True
  | a, b, c::L => 0 < area a b c ∧ BankTurns b c L

theorem Trail.bankTurns (h : Trail S P a b L t) : BankTurns a b L := by
  induction h with
  | last => trivial
  | step _ corner _ ih => exact ⟨corner.turn, ih⟩

/-- Check all internal slots against their incoming and outgoing edges. -/
def BankFans : ℂ → ℂ → List ℂ → (ℕ → List (ℂ × ℂ × ℂ)) → Prop
  | _, _, [], _ => True
  | a, b, c::L, f => Fan a b c (f 0) ∧ BankFans b c L (fun i => f (i+1))

theorem BankFans.at_slot {f : ℕ → List (ℂ × ℂ × ℂ)} {u v w : ℂ} {M : List ℂ}
    (h : BankFans a b L f) (i : ℕ) (slot : (a::b::L).drop i = u::v::w::M) :
    Fan u v w (f i) := by
  induction i generalizing a b L f with
  | zero =>
    cases L with
    | nil => simp at slot
    | cons c L =>
      simp only [List.drop_zero, List.cons.injEq] at slot
      obtain ⟨rfl, rfl, rfl, rfl⟩ := slot
      exact h.1
  | succ i ih =>
    cases L with
    | nil =>
      have hn := congrArg List.length slot
      simp only [List.length_drop, List.length_cons, List.length_nil] at hn
      omega
    | cons c L => exact ih (a := b) (b := c) (L := L) (f := fun j => f (j+1)) h.2 slot

theorem Triangulation.front (T : Triangulation P a b (c::L) t K) : 0 < area a b c := by
  cases T with
  | triangle turn | loop turn | clip turn _ | insert _ turn _ _ => exact turn

/-- In the clip case the old turn b,c,d is split by ca. The two
strict inequalities follow from the clipped triangle and the first
triangle of the remainder. No tree-edge hypothesis on ac is needed. -/
theorem Triangulation.fans (T : Triangulation P a b L t K) (h : BankTurns a b L) :
    BankFans a b L T.incident := by
  induction T with
  | triangle turn => exact ⟨.whole turn, trivial⟩
  | @loop a b c turn =>
    exact ⟨.whole turn, .whole (by rw [← cycle a b c]; exact turn), trivial⟩
  | @clip a b c t K L turn rest ih =>
    cases L with
    | nil => cases rest
    | cons d L =>
      have h' : BankTurns b c (d::L) := h.2
      have g := ih ⟨rest.front, h'.2⟩
      have cut : InAngle b c d a := by
        unfold InAngle
        rw [← cycle a b c, ← cycle a c d]
        exact ⟨turn, rest.front⟩
      exact ⟨.whole turn, .cut h'.1 cut g.1, g.2⟩
  | insert _ turn inside rest ih =>
    have g := ih ⟨rest.front, h.2⟩
    exact ⟨.cut turn inside g.1, g.2⟩

theorem Fill.fans (h : Fill P a b L t K) (bank : Trail S P a b L t) :
    ∃ T : Triangulation P a b L t K, BankFans a b L T.incident := by
  obtain ⟨T⟩ := h.triangulation
  exact ⟨T, T.fans bank.bankTurns⟩

/-- Every consecutive triple of the original bank has the fan of
triangles at that particular occurrence of its middle vertex. -/
theorem Triangulation.fan_at {u v w : ℂ} {M : List ℂ} (T : Triangulation P a b L t K)
    (bank : Trail S P a b L t) (i : ℕ) (slot : (a::b::L).drop i = u::v::w::M) :
    Fan u v w (T.incident i) :=
  (T.fans bank.bankTurns).at_slot i slot

end GilbertPollak.Plane.Gap
end
end

/-! ## Realize -/
section
/-!
A topological form of the surface construction. The surface only needs
to be Hausdorff and connected. There is no metric to supply, and we
can check the interior by assembling convex tiles on connected overlaps.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}
  {R : Reciprocal a b P l} {S : Set ℂ}

def TopModel.Shelled [TopologicalSpace D] (H : TopModel R D) : Prop :=
  Shell (fun x : {x | H.inside x} => H.p x) Set.univ

theorem TopModel.realize [t : TopologicalSpace D] [T2Space D] [ConnectedSpace D]
    (H : TopModel R D) (hs : H.Shelled) : HasCap R := by
  obtain ⟨m,he,_,straight⟩ := sheet_metric H.p H.continuous H.tiles H.fin H.cover
    (fun T ht => ⟨(H.tile T ht).1,(H.tile T ht).2.1,(H.tile T ht).2.2.1⟩)
  subst t
  let _ := m
  have hc : IsPreconnected {x | H.inside x} := by
    have hu := (show Shell _ _ from hs).connected.isPreconnected
    exact isPreconnected_iff_preconnectedSpace.mpr (preconnectedSpace_iff_univ.mpr hu)
  exact H.cap straight (sheet_ray H.p straight) hc (Shell.lift hs)

def HasModel (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (_ : ConnectedSpace D)
    (H : TopModel R D), H.Shelled

theorem HasModel.hasCap (model : HasModel R) : HasCap R := by
  obtain ⟨_,_,_,_,H,hs⟩ := model
  exact H.realize hs

/-- An explicit finite positive triangulation in every gap. The angular
certificates refer to bank occurrences, not to arbitrary points of the
developed plane. -/
def Triangulated (R : Reciprocal a b P l) (S : Set ℂ) : Prop :=
  ∀ i ≤ R.n,
    let s := R.p (Network.nextMark R.n i)
    let t := R.p i
    ∃ (C : Recipe S (insert a P) s t)
      (T : Triangulation (insert a P) s C.first C.inner t C.outside),
      BankFans s C.first C.inner T.incident

theorem Recipes.triangulated (h : Recipes R S) : Triangulated R S := by
  intro i hi
  obtain ⟨C⟩ := h i hi
  obtain ⟨T,ht⟩ := C.fill.fans C.trail
  exact ⟨C,T,ht⟩

theorem Reciprocal.triangulated (R : Reciprocal a b P l)
    (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) : Triangulated R S :=
  (R.recipes T many).triangulated

/-- Open construction step. Realize the finite triangulations along
the bank paths, giving different copies to distinct exposed occurrences. -/
def RealizationLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Triangulated R S → HasModel R

theorem gilbert_pollak_of_realization (realize : RealizationLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T := by
  apply gilbert_pollak_of_embedded
  rintro a b P l R ha hm ⟨S,tree⟩
  exact (realize a b P l R S ha hm tree (R.triangulated tree hm)).hasCap

theorem realization_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Triangulated R S ∧ ¬ HasModel R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,⟨S,tree⟩,absent⟩ := embedded_obstruction h
  exact ⟨T,a,b,R,S,prime,ha,hm,fail,tree,R.triangulated tree (by rwa [insert_erase ha]),
    fun model => absent model.hasCap⟩

end GilbertPollak.Plane

/-! The global shell condition follows from gluing individual gaps
along their tree edges. The reciprocal triangulation supplies the
order. We use only connectedness at each common edge and a common
point of the three gaps at each fork. -/
namespace GilbertPollak.Plane
open Rows Set
variable {X : Type} [TopologicalSpace X] {p : X → ℂ}
  {i j : ℕ} {E : Edges} {D : Weight}

def band (B : ℕ → Set X) (i j : ℕ) : Set X :=
  {x | ∃ k, i ≤ k ∧ k ≤ j ∧ x ∈ B k}

omit [TopologicalSpace X] in
theorem band_union (B : ℕ → Set X) {k : ℕ} (h : i ≤ k) (g : k ≤ j) :
    band B i j = band B i k ∪ band B k j := by
  ext x
  constructor
  · rintro ⟨q,hq,hq',hx⟩
    exact (le_total q k).elim (fun h => Or.inl ⟨q,hq,h,hx⟩)
      (fun h => Or.inr ⟨q,h,hq',hx⟩)
  · rintro (⟨q,hq,hq',hx⟩ | ⟨q,hq,hq',hx⟩)
    · exact ⟨q,hq,hq'.trans g,hx⟩
    · exact ⟨q,h.trans hq,hq',hx⟩

private theorem disk_base (h : Disk D i j E) : E i j := by
  cases h with
  | side => exact ⟨rfl,rfl⟩
  | split => exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem Shell.assemble (B : ℕ → Set X) (disk : Disk D i j E)
    (caps : ∀ s, i ≤ s → s ≤ j → Shell p (B s))
    (meet : ∀ s t, i ≤ s → s < t → t ≤ j → (B s ∩ B t).Nonempty → E s t)
    (edges : ∀ s t, E s t → IsConnected (B s ∩ B t))
    (corners : ∀ s t u, E s t → E t u → E s u → (B t ∩ (B s ∩ B u)).Nonempty) :
    Shell p (band B i j) := by
  induction disk with
  | side i =>
    have h : band B i (i+1) = B i ∪ B (i+1) := by
      ext x
      constructor
      · rintro ⟨s,hs,hs',hx⟩
        rcases show s = i ∨ s = i+1 by omega with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx|hx)
        · exact ⟨i,le_rfl,by omega,hx⟩
        · exact ⟨i+1,by omega,le_rfl,hx⟩
    rw [h]
    exact .join (caps i le_rfl (by omega)) (caps _ (by omega) le_rfl)
      (edges _ _ ⟨rfl,rfl⟩)
  | @split i k j E F l r _ ih ir =>
    have hik := l.lt
    have hkj := r.lt
    have lm (s t : ℕ) (hs : i ≤ s) (st : s < t) (ht : t ≤ k) (hx : (B s ∩ B t).Nonempty) :
        E s t := by
      rcases meet s t hs st (by omega) hx with h|h|⟨_,h⟩
      · exact h
      · have := r.bounds h
        omega
      · omega
    have rm (s t : ℕ) (hs : k ≤ s) (st : s < t) (ht : t ≤ j) (hx : (B s ∩ B t).Nonempty) :
        F s t := by
      rcases meet s t (by omega) st ht hx with h|h|⟨h,_⟩
      · have := l.bounds h
        omega
      · exact h
      · omega
    have left := ih (fun s a b => caps s a (by omega)) lm
      (fun s t h => edges s t (Or.inl h))
      (fun s t u a b c => corners s t u (Or.inl a) (Or.inl b) (Or.inl c))
    have right := ir (fun s a b => caps s (by omega) b) rm
      (fun s t h => edges s t (Or.inr (Or.inl h)))
      (fun s t u a b c => corners s t u (Or.inr (Or.inl a)) (Or.inr (Or.inl b))
        (Or.inr (Or.inl c)))
    rw [band_union B hik.le hkj.le]
    apply left.join right
    have eq : band B i k ∩ band B k j = B k ∪ (B i ∩ B j) := by
      ext x
      constructor
      · rintro ⟨⟨s,hs,hs',hx⟩,⟨t,ht,ht',hy⟩⟩
        rcases hs'.eq_or_lt with rfl | h₁
        · exact Or.inl hx
        rcases ht.eq_or_lt with rfl | h₂
        · exact Or.inl hy
        rcases meet s t hs (by omega) ht' ⟨x,hx,hy⟩ with e|e|⟨rfl,rfl⟩
        · have := l.bounds e
          omega
        · have := r.bounds e
          omega
        · exact Or.inr ⟨hx,hy⟩
      · rintro (hx|⟨hx,hy⟩)
        · exact ⟨⟨k,hik.le,le_rfl,hx⟩,⟨k,le_rfl,hkj.le,hx⟩⟩
        · exact ⟨⟨i,le_rfl,hik.le,hx⟩,⟨j,hkj.le,le_rfl,hy⟩⟩
    rw [eq]
    have base := edges i j (Or.inr (Or.inr ⟨rfl,rfl⟩))
    apply IsConnected.union _ (caps k hik.le hkj.le).connected base
    exact corners i k j (Or.inl (disk_base l)) (Or.inr (Or.inl (disk_base r)))
      (Or.inr (Or.inr ⟨rfl,rfl⟩))

end GilbertPollak.Plane

namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [TopologicalSpace D]
  {R : Reciprocal a b P l}

namespace TopModel
variable (H : TopModel R D)

/-- The part of a gap that is in the open surface. -/
def piece (i : ℕ) : Set {x | H.inside x} := {z | H.gap i z.val}

/-- Finite gluing conditions. In a cap the triangles are attached in
the order of the recursion. Neighboring caps share their common bank
edge, and the three caps at a fork meet at the junction. -/
structure Joined : Prop where
  piecewise : ∀ i ≤ R.n, Shell (fun x : {x | H.inside x} => H.p x) (H.piece i)
  shared : ∀ i j, R.E i j → IsConnected (H.piece i ∩ H.piece j)
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    (H.piece k ∩ (H.piece i ∩ H.piece j)).Nonempty

theorem shelled (j : H.Joined) : H.Shelled := by
  have full : band H.piece 0 R.n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T,ht,hx⟩ := H.cover x.val
    obtain ⟨i,hi⟩ := (H.tile T ht).2.2.2
    exact ⟨i,Nat.zero_le _,H.finite i x.val (hi _ hx),hi _ hx⟩
  unfold Shelled
  rw [← full]
  apply Shell.assemble H.piece R.disk (fun s _ hs => j.piecewise s hs) _ j.shared j.fork
  rintro i k _ hik _ ⟨x,hi,hk⟩
  rcases H.meet i k x hi hk with he|he|he
  · exact (hik.ne he).elim
  · exact he
  · exact (hik.asymm (R.disk.bounds he).2.1).elim

theorem connected_inside (j : H.Joined) : IsConnected {x | H.inside x} := by
  have hi := (show Shell _ _ from H.shelled j).connected
  exact isConnected_iff_connectedSpace.mpr (connectedSpace_iff_univ.mpr hi)

end TopModel

def HasJoinedModel (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (H : TopModel R D), H.Joined

theorem HasJoinedModel.model (h : HasJoinedModel R) : HasModel R := by
  obtain ⟨D,t,t2,H,j⟩ := h
  exact ⟨D,t,t2,H.connected (H.connected_inside j),H,H.shelled j⟩

/-- Sufficient local gluing lemma. It asks for no global topological
classification, numerical inequality, or analytic property of a height. -/
def LocalGluingLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Triangulated R S → HasJoinedModel R

theorem gilbert_pollak_of_local_gluing (glue : LocalGluingLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_realization
    (fun a b P l R S ha hm he ht => (glue a b P l R S ha hm he ht).model)

end GilbertPollak.Plane
end
end

/-! ## Sheets -/
section
/-!
A finite family of convex planar pieces with point identifications.
D is just a type. We construct its topology, allowing different elements
of D to have the same developed coordinate. All tests on closed sets in
the input are in the ordinary complex plane.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric
open scoped Topology
variable {D : Type}

/-- A finite collection of pieces. On each one the development is
injective, and common points of any pair form a closed planar set. -/
structure Sheets (D : Type) where
  p : D → ℂ
  tiles : Set (Set D)
  fin : tiles.Finite
  cover : ∀ x, ∃ T ∈ tiles, x ∈ T
  compact : ∀ T ∈ tiles, IsCompact (p '' T)
  injective : ∀ T ∈ tiles, InjOn p T
  convex : ∀ T ∈ tiles, Convex ℝ (p '' T)
  closed : ∀ T ∈ tiles, ∀ U ∈ tiles, IsClosed (p '' (T ∩ U))

namespace Sheets
variable (B : Sheets D)

def Near (x y : D) : Prop := ∃ T ∈ B.tiles, x ∈ T ∧ y ∈ T

theorem self (x : D) : B.Near x x := by
  obtain ⟨T,ht,hx⟩ := B.cover x
  exact ⟨T,ht,hx,hx⟩

def Supported (x : D) (s : Set D) : Prop :=
  ∃ r > 0, ∀ y, B.Near x y → dist (B.p y) (B.p x) < r → y ∈ s

def Induced (t : TopologicalSpace D) : Prop :=
  letI := t
  T2Space D ∧ Continuous B.p ∧ (∀ T ∈ B.tiles, IsCompact T) ∧
    ∀ x : D, ∀ s : Set D, s ∈ 𝓝 x ↔ B.Supported x s

theorem near_eq {x y : D} (h : B.Near x y) (eq : B.p x = B.p y) : x = y := by
  obtain ⟨T,ht,hx,hy⟩ := h
  exact B.injective T ht hx hy eq

end Sheets
end GilbertPollak.Plane
end
end

/-! ## Exposed -/
section
/-! A straight free edge belongs to one closed triangle. Its open
interval is intrinsically connected with both endpoints in its closure. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Metric
variable {D : Type}

/-- An exposed edge parametrized by an affine segment. -/
structure Edge (B : Sheets D) (a b : D) where
  f : ℝ → D
  start : f 0 = a
  stop : f 1 = b
  tile : ∃ T ∈ B.tiles, ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ T
  formula : ∀ t ∈ Icc (0 : ℝ) 1, B.p (f t) = B.p a + t • (B.p b - B.p a)

namespace Edge
variable {B : Sheets D} {a b : D} (L : B.Edge a b)

def pts : Set D := L.f '' Ioo 0 1

variable [t : TopologicalSpace D] (h : B.Induced t)
include h

theorem cont : ContinuousOn L.f (Icc 0 1) := by
  obtain ⟨T,ht,ht'⟩ := L.tile
  have hc : ContinuousOn (B.p ∘ L.f) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn.congr L.formula
  intro u hu
  rw [ContinuousWithinAt,Filter.tendsto_def]
  intro U hU
  obtain ⟨r, hr, h⟩ := (h.2.2.2 _ _).mp hU
  filter_upwards [(hc u hu).tendsto (ball_mem_nhds _ hr), self_mem_nhdsWithin] with v hv hv'
  exact h _ ⟨T,ht,ht' u hu,ht' v hv'⟩ hv

theorem connected : IsConnected L.pts :=
  (isConnected_Ioo zero_lt_one).image L.f ((L.cont h).mono Ioo_subset_Icc_self)

theorem ends : a ∈ closure L.pts ∧ b ∈ closure L.pts := by
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : L.f u ∈ closure L.pts := by
    apply (((L.cont h) u hu).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo zero_ne_one]
  simpa only [L.start,L.stop] using
    And.intro (he 0 ⟨le_rfl,zero_le_one⟩) (he 1 ⟨zero_le_one,le_rfl⟩)

end Edge
end GilbertPollak.Plane.Sheets
end
end

/-! ## SheetsTopology -/
section
/-!
The topology of a finite collection of planar sheets.

The open sets contain a small supported neighborhood of each point.
Closed planar pairwise intersections imply every tile is closed in this
topology. Removing tiles not containing the center then gives an open
neighborhood on which no new incident tile can appear. This both
identifies the neighborhood filter and separates coincident projections.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Metric
open scoped Topology

variable {D : Type} (B : Sheets D)

@[instance_reducible]
private def tileTopology : TopologicalSpace D where
  IsOpen U := ∀ x ∈ U, B.Supported x U
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hu hv x hx
    obtain ⟨r, hr, hU⟩ := hu x hx.1
    obtain ⟨s, hs, hV⟩ := hv x hx.2
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y hy hd
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
    exact ⟨hU y hy h₁, hV y hy h₂⟩
  isOpen_sUnion := by
    rintro F ho x ⟨U, hu, hx⟩
    obtain ⟨r, hr, h⟩ := ho U hu x hx
    exact ⟨r, hr, fun y hy hd => ⟨U, hu, h y hy hd⟩⟩

/-- In every incident tile, the overlap with a fixed tile missing the
center has closed image avoiding the developed center. Finiteness lets
us avoid all those images at once. -/
private theorem avoid_tile {T : Set D} (ht : T ∈ B.tiles)
    (x : D) (hx : x ∈ Tᶜ) : B.Supported x Tᶜ := by
  let F := {U ∈ B.tiles | x ∈ U}
  let K := ⋃ U ∈ F, B.p '' (U ∩ T)
  have hf : F.Finite := B.fin.sep _
  have hc : IsClosed K := hf.isClosed_biUnion (fun U hu => B.closed U hu.1 T ht)
  have hmiss : B.p x ∈ Kᶜ := by
    intro h
    obtain ⟨U, hu, y, ⟨hy, hyt⟩, he⟩ := mem_iUnion₂.mp h
    exact hx ((B.injective U hu.1 hy hu.2 he) ▸ hyt)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hmiss
  refine ⟨r, hr, ?_⟩
  rintro y ⟨U, hu, hxu, hyu⟩ hd hyt
  exact hball (mem_ball.mpr hd) (mem_iUnion₂.mpr ⟨U, ⟨hu, hxu⟩, y, ⟨hyu, hyt⟩, rfl⟩)

/-- The inverse on a single tile is continuous on the compact planar
image, including at the tile boundary and at shared points. -/
private theorem compact_tile [TopologicalSpace D]
    (ho : ∀ U : Set D, IsOpen U → ∀ x ∈ U, B.Supported x U)
    (T : Set D) (ht : T ∈ B.tiles) : IsCompact T := by
  let K := B.p '' T
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (B.compact T ht)
  have pick (z : K) : ∃ x ∈ T, B.p x = z.val := z.property
  choose g hg he using pick
  have hcont : Continuous g := by
    apply continuous_def.mpr
    intro U hu
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, h⟩ := ho U hu (g z) hz
    refine ⟨r, hr, ?_⟩
    intro w hw
    apply h (g w) ⟨T, ht, hg z, hg w⟩
    rw [he w, he z]
    exact hw
  have image : range g = T := by
    refine Subset.antisymm (range_subset_iff.mpr hg) ?_
    intro x hx
    let z : K := ⟨B.p x, mem_image_of_mem B.p hx⟩
    exact ⟨z, B.injective T ht (hg z) hx (he z)⟩
  rw [← image]
  exact isCompact_range hcont

/-- The intrinsic topology is Hausdorff, makes every tile compact,
and has exactly the prescribed supported neighborhoods. -/
theorem induce : ∃ t : TopologicalSpace D, B.Induced t := by
  let _ : TopologicalSpace D := B.tileTopology
  have op (U : Set D) : IsOpen U ↔ ∀ x ∈ U, B.Supported x U := Iff.rfl
  have closed (T : Set D) (ht : T ∈ B.tiles) : IsClosed T :=
    isOpen_compl_iff.mp ((op _).mpr (B.avoid_tile ht))
  let V (x : D) := (⋃₀ {T ∈ B.tiles | x ∉ T})ᶜ
  have hv (x : D) : IsOpen (V x) :=
    ((B.fin.sep (fun T => x ∉ T)).isClosed_sUnion (fun T ht => closed T ht.1)).isOpen_compl
  have center (x : D) : x ∈ V x := by
    rintro ⟨T, ⟨_, hx⟩, ht⟩
    exact hx ht
  have incident {x y : D} (hy : y ∈ V x) {T : Set D} (ht : T ∈ B.tiles) (hyt : y ∈ T) :
      x ∈ T := by
    by_contra hn
    exact hy ⟨T, ⟨ht, hn⟩, hyt⟩
  have hp : Continuous B.p := by
    apply continuous_def.mpr
    intro U hu
    apply (op _).mpr
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu (B.p x) hx
    exact ⟨r, hr, fun _ _ hd => hball (mem_ball.mpr hd)⟩
  refine ⟨B.tileTopology, ?_, hp, B.compact_tile (fun U => (op U).mp), ?_⟩
  · constructor
    intro x y hne
    by_cases he : B.p x = B.p y
    · refine ⟨V x, V y, hv x, hv y, center x, center y, disjoint_left.mpr ?_⟩
      intro z hx hy
      obtain ⟨T, ht, hz⟩ := B.cover z
      exact hne (B.injective T ht (incident hx ht hz) (incident hy ht hz) he)
    · obtain ⟨U, W, hu, hw, hx, hy, hd⟩ := t2_separation he
      exact ⟨B.p ⁻¹' U, B.p ⁻¹' W, hu.preimage hp, hw.preimage hp, hx, hy,
        disjoint_left.mpr (fun _ hz hz' => disjoint_left.mp hd hz hz')⟩
  · intro x s
    constructor
    · intro hs
      obtain ⟨U, hsub, hu, hx⟩ := mem_nhds_iff.mp hs
      obtain ⟨r, hr, h⟩ := (op U).mp hu x hx
      exact ⟨r, hr, fun y hy hd => hsub (h y hy hd)⟩
    · rintro ⟨r, hr, h⟩
      have hnear : IsOpen (V x ∩ B.p ⁻¹' ball (B.p x) r) :=
        (hv x).inter (isOpen_ball.preimage hp)
      refine Filter.mem_of_superset (hnear.mem_nhds ⟨center x, mem_ball_self hr⟩) ?_
      intro y hy
      obtain ⟨T, ht, hyt⟩ := B.cover y
      exact h y ⟨T, ht, incident hy.1 ht hyt, hyt⟩ hy.2

end GilbertPollak.Plane.Sheets
end
end

/-! ## SheetsPatch -/
section
/-!
Turning a local coordinate window into a topological patch. A closed
set in the sheets meets the tiles incident to the center in a compact
set. Its developed image therefore gives a closed test for membership
in the inverse image under the lift.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets

open Set Metric
open scoped Topology
variable {D : Type}

/-- Local coordinates before any topology on D has been chosen.
Uniqueness is required only among points sharing a tile with x. -/
structure Window (B : Sheets D) (x : D) (K : Set ℂ) where
  r : ℝ
  pos : 0 < r
  lift : ℂ → D
  center : lift 0 = x
  locality : ∀ z ∈ ball (0 : ℂ) r ∩ K, B.Near x (lift z)
  unique : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ y, B.Near x y → B.p y = B.p x + z → y = lift z
  dev : ∀ z ∈ ball (0 : ℂ) r ∩ K, B.p (lift z) = B.p x + z
  around : ∀ y, B.Near x y → dist (B.p y) (B.p x) < r → B.p y - B.p x ∈ K

namespace Window
variable [t : TopologicalSpace D] {B : Sheets D} {x : D} {K : Set ℂ}

private theorem incident_compact (h : B.Induced t) (x : D) :
    IsCompact {y | B.Near x y} := by
  let F := {T ∈ B.tiles | x ∈ T}
  have hf : F.Finite := B.fin.subset (fun _ hT => hT.1)
  have he : {y | B.Near x y} = ⋃ T ∈ F, T := by
    ext y
    constructor
    · rintro ⟨T, ht, hx, hy⟩
      exact mem_biUnion (show T ∈ F from ⟨ht, hx⟩) hy
    · intro hy
      obtain ⟨T, ht, hy'⟩ := mem_iUnion₂.mp hy
      exact ⟨T, ht.1, ht.2, hy'⟩
  rw [he]
  exact hf.isCompact_biUnion (fun T hT => h.2.2.1 T hT.1)

variable (c : B.Window x K)

/-- On the window, the lift lands in a closed set precisely when its
developed coordinate belongs to that set's image on the incident tiles. -/
theorem continuous (h : B.Induced t) :
    ContinuousOn c.lift (ball (0 : ℂ) c.r ∩ K) := by
  apply continuousOn_iff_isClosed.mpr
  intro T hT
  let F := {y | B.Near x y} ∩ T
  have hc : IsClosed (B.p '' F) :=
    (((incident_compact h x).inter_right hT).image h.2.1).isClosed
  have ht : Continuous (fun z : ℂ => B.p x + z) := continuous_const.add continuous_id
  refine ⟨(fun z => B.p x + z) ⁻¹' (B.p '' F), hc.preimage ht, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hw⟩
    exact ⟨⟨c.lift z, ⟨c.locality z hw, hz⟩, c.dev z hw⟩, hw⟩
  · rintro ⟨⟨y, ⟨hy, hyT⟩, he⟩, hw⟩
    have eq := c.unique z hw y hy he
    rw [eq] at hyT
    exact ⟨hyT, hw⟩

theorem image_mem_nhds (h : B.Induced t) :
    c.lift '' (ball (0 : ℂ) c.r ∩ K) ∈ 𝓝 x := by
  apply (h.2.2.2 x _).mpr
  refine ⟨c.r, c.pos, ?_⟩
  intro y hy hd
  have hz : B.p y - B.p x ∈ ball (0 : ℂ) c.r ∩ K :=
    ⟨by rwa [mem_ball, dist_zero_right, ← dist_eq_norm], c.around y hy hd⟩
  exact ⟨_, hz, (c.unique _ hz y hy (by rw [add_sub_cancel])).symm⟩

/-- Passing to the induced topology preserves the radius and the entire
chosen lift, including its values outside the window. -/
theorem patch (h : B.Induced t) :
    ∃ C : Patch B.p x K, C.r = c.r ∧ C.lift = c.lift := by
  exact ⟨⟨c.r, c.pos, c.lift, c.center, c.continuous h, c.dev, c.image_mem_nhds h⟩,
    rfl, rfl⟩

end Window
end GilbertPollak.Plane.Sheets
end
end

/-! ## SheetsPolar -/
section
/-!
Polar sectors on finitely many sheets. A ray stays in one tile, and
the angles on each tile form a closed set. These conditions give the
two continuities of a polar sector in the induced topology.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Filter
open scoped Topology

/-- Local data at a corner before putting a topology on the sheets. -/
structure FanChart {D : Type} (B : Sheets D) (inside : D → Prop)
    (x : D) (F G : Set D) where
  r : ℝ
  pos : 0 < r
  u : ℝ → ℂ
  unit : ∀ t ∈ Ioo (0 : ℝ) 1, ‖u t‖ = 1
  f : ℝ → ℝ → D
  center : ∀ t ∈ Icc (0 : ℝ) 1, f 0 t = x
  dev : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc (0 : ℝ) 1, B.p (f s t) = B.p x + s • u t
  ray : ∀ t ∈ Icc (0 : ℝ) 1, ∃ T ∈ B.tiles, ∀ s ∈ Icc 0 r, f s t ∈ T
  cont : ContinuousOn u (Icc 0 1)
  closed : ∀ s ∈ Ioc 0 r, ∀ T ∈ B.tiles, IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ f s t ∈ T}
  simple : ∀ s ∈ Ioc 0 r, InjOn (f s) (Icc 0 1)
  first : ∀ s ∈ Ioc 0 r, f s 0 ∈ F
  last : ∀ s ∈ Ioc 0 r, f s 1 ∈ G
  inward : ∀ s ∈ Ioc 0 r, ∀ t ∈ Ioo (0 : ℝ) 1, inside (f s t)
  orientation : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 t, w ∈ Ioo (0 : ℝ) 1 →
    (t < w → 0 < wedge (u t) (u w)) ∧ (w < t → wedge (u t) (u w) < 0)
  covers : B.Supported x {y | inside y → ∃ s ∈ Ioc 0 r, ∃ t ∈ Ioo (0 : ℝ) 1, f s t = y}

variable {D : Type} [t : TopologicalSpace D] {B : Sheets D}

/-- Continuity of a lift into a compact tile follows by testing closed
sets in that tile after developing them into the plane. -/
private theorem continuous_tile (h : B.Induced t) {T : Set D} (hT : T ∈ B.tiles)
    {S : Set ℝ} {f : ℝ → D} (hf : MapsTo f S T) (hg : ContinuousOn (B.p ∘ f) S) :
    ContinuousOn f S := by
  apply continuousOn_iff_isClosed.mpr
  intro U hU
  have hc := (((h.2.2.1 T hT).inter_right hU).image h.2.1).isClosed
  obtain ⟨V, hV, he⟩ := continuousOn_iff_isClosed.mp hg _ hc
  refine ⟨V, hV, ?_⟩
  rw [← he]
  ext z
  constructor
  · intro hz
    exact ⟨⟨f z, ⟨hf hz.2, hz.1⟩, rfl⟩, hz.2⟩
  · rintro ⟨⟨w, ⟨hw, hw'⟩, heq⟩, hz⟩
    have eq : w = f z := B.injective T hT hw (hf hz) heq
    exact ⟨show f z ∈ U from eq ▸ hw', hz⟩

theorem FanChart.polar {inside : D → Prop} {x : D} {F G : Set D}
    (c : B.FanChart inside x F G) (h : B.Induced t) : Nonempty (Polar B.p inside x F G) := by
  refine ⟨⟨c.r, c.pos, c.u, c.unit, c.f, c.center, c.dev, ?_, ?_, c.simple, c.first,
    c.last, c.inward, c.orientation, (h.2.2.2 _ _).mpr c.covers⟩⟩
  · intro a ha
    obtain ⟨T, hT, hmem⟩ := c.ray a ha
    refine continuous_tile h hT (fun s hs => hmem s hs) ?_
    have hc : Continuous (fun s : ℝ => B.p x + s • c.u a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousOn.congr (fun s hs => c.dev s hs a ha)
  · intro s hs
    let _ : Fintype B.tiles := B.fin.fintype
    let J (T : ↥B.tiles) := {a | a ∈ Icc (0 : ℝ) 1 ∧ c.f s a ∈ T.val}
    have cover : Icc (0 : ℝ) 1 ⊆ ⋃ T, J T := by
      intro a ha
      obtain ⟨T, hT, hm⟩ := B.cover (c.f s a)
      exact mem_iUnion.mpr ⟨⟨T, hT⟩, ha, hm⟩
    have hc : ContinuousOn (fun a => B.p x + s • c.u a) (Icc 0 1) :=
      continuousOn_const.add (c.cont.const_smul s)
    refine ContinuousOn.mono ((locallyFinite_of_finite J).continuousOn_iUnion
      (fun T => c.closed s hs T.val T.property) ?_) cover
    intro T
    refine continuous_tile h T.property (fun _ ha => ha.2) ?_
    exact hc.congr_mono (fun a ha => c.dev s ⟨hs.1.le, hs.2⟩ a ha.1) (fun _ ha => ha.1)

end GilbertPollak.Plane.Sheets
end
end

/-! ## SheetsShell -/
section
/-!
Shells on a selected part of a finite collection of planar sheets.
We first embed each compact tile. Restricting that embedding also
handles intersections which need not themselves be compact.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set

variable {D : Type}

/-- Assemble the selected parts of tiles by joining along nonempty
overlaps that develop convexly within one common tile. -/
inductive Stack (B : Sheets D) (I : D → Prop) : Set {x | I x} → Prop
  | tile {T : Set D} (ht : T ∈ B.tiles)
      (ne : (Subtype.val ⁻¹' T : Set {x | I x}).Nonempty)
      (cv : Convex ℝ ((fun x : {x | I x} => B.p x) '' (Subtype.val ⁻¹' T))) :
      Stack B I (Subtype.val ⁻¹' T)
  | join {V W : Set {x | I x}} (left : Stack B I V) (right : Stack B I W)
      (sub : ∃ T ∈ B.tiles, ∀ x ∈ V ∩ W, x.val ∈ T)
      (ne : (V ∩ W).Nonempty)
      (cv : Convex ℝ ((fun x : {x | I x} => B.p x) '' (V ∩ W))) :
      Stack B I (V ∪ W)

variable [t : TopologicalSpace D] {B : Sheets D} {I : D → Prop} {U : Set {x | I x}}

theorem embedding_part (h : B.Induced t)
    (sub : ∃ T ∈ B.tiles, ∀ x ∈ U, x.val ∈ T) :
    Topology.IsEmbedding (fun x : U => B.p x.val.val) := by
  obtain ⟨T, ht, hs⟩ := sub
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp (h.2.2.1 T ht)
  have cont : Continuous (fun x : T => B.p x) := h.2.1.comp continuous_subtype_val
  have inj : Function.Injective (fun x : T => B.p x) :=
    fun x y eq => Subtype.ext (B.injective T ht x.property y.property eq)
  have emb : Topology.IsEmbedding (fun x : U => x.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  exact (cont.isClosedEmbedding inj).isEmbedding.comp
    (emb.codRestrict T (fun x => hs x.val x.property))

theorem connected_part (h : B.Induced t)
    (sub : ∃ T ∈ B.tiles, ∀ x ∈ U, x.val ∈ T) (ne : U.Nonempty)
    (cv : Convex ℝ ((fun x : {x | I x} => B.p x) '' U)) : IsConnected U := by
  have emb := embedding_part h sub
  have he : range (fun x : U => B.p x.val.val) = (fun x : {x | I x} => B.p x) '' U := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  apply isConnected_iff_connectedSpace.mpr
  apply emb.toHomeomorph.connectedSpace_iff.mpr
  apply isConnected_iff_connectedSpace.mp
  rw [he]
  exact (cv.isPathConnected (ne.image _)).isConnected

theorem Stack.shell (g : B.Stack I U) (h : B.Induced t) :
    Shell (fun x : {x | I x} => B.p x) U := by
  induction g with
  | @tile T ht ne cv =>
    let _ : T2Space D := h.1
    refine .tile ((h.2.2.1 T ht).isClosed.preimage continuous_subtype_val) cv ?_ ne
    exact embedding_part h ⟨T, ht, fun _ hx => hx⟩
  | join _ _ sub ne cv hl hr =>
    exact .join hl hr (connected_part h sub ne cv)

end GilbertPollak.Plane.Sheets
end
end

/-! ## Development -/
section
/-!
A finite family of planar tiles with incidence data, before equipping
the assembly with a topology or metric. A point may occur more than
once in the plane. The incidence sets determine which copies are joined.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Classical Topology
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}

/-- The intersection of two caps inside the disk is an edge segment.
Its endpoints can be absent, for instance if a leaf is an endpoint. -/
def Sheets.Interval (B : Sheets D) {I : D → Prop} (U : Set {x | I x}) : Prop :=
  (∃ T ∈ B.tiles, ∀ x ∈ U, x.val ∈ T) ∧ U.Nonempty ∧
    Convex ℝ ((fun x : {x | I x} => B.p x) '' U)

structure Development (R : Reciprocal a b P l) (D : Type) where
  B : Sheets D
  inside : D → Prop
  charts : ∀ x, inside x → ∃ C : B.Window x Set.univ,
    ∀ z ∈ Metric.ball (0 : ℂ) C.r, inside (C.lift z)
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i x, gap i x → ∃ T ∈ B.tiles, x ∈ T ∧ ∀ z ∈ T, gap i z
  tile : ∀ T ∈ B.tiles, ∃ i, ∀ x ∈ T, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ B.p x = c + t • ray c d) ∧
      (inside x → B.Supported x {y |
        (gap i y → wedge (ray c d) (B.p y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (B.p y - c))})
  M : Finset D
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, B.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, B.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, B.Edge (start w) (stop w)
  out : ∀ w z, z ∈ (side w).pts → ¬ inside z
  collar : ∀ w z, z ∈ (side w).pts →
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : B.Window z {v | 0 ≤ N v}),
      ∀ v ∈ halfDisk N C.r, (inside (C.lift v) ↔ 0 < N v) ∧
        (0 < N v → 0 < wedge (B.p (stop w) - B.p (start w)) (B.p (C.lift v) - B.p (start w)))
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  polar : ∀ m : ↥M, B.FanChart inside m (side (start.symm m)).pts (side (stop.symm m)).pts
  stack : ∀ i ≤ R.n, B.Stack inside {x | gap i x.val}
  shared : ∀ i j, R.E i j → B.Interval (I := inside) {x | gap i x.val ∧ gap j x.val}
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    ∃ x, inside x ∧ gap k x ∧ gap i x ∧ gap j x

namespace Development
variable {R : Reciprocal a b P l} (H : Development R D)
section
variable [t : TopologicalSpace D] (h : H.B.Induced t)
include h

theorem closed_gap (i : ℕ) : IsClosed {z | H.gap i z} := by
  let _ := h.1
  let F := {T ∈ H.B.tiles | ∀ z ∈ T, H.gap i z}
  have fin : F.Finite := H.B.fin.subset fun _ ht => ht.1
  have he : {z | H.gap i z} = ⋃₀ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨T,ht,hx',hg⟩ := H.closed i x hx
      exact ⟨T,⟨ht,hg⟩,hx'⟩
    · rintro ⟨T,ht,hx⟩
      exact ht.2 x hx
  rw [he]
  exact (fin.isCompact_sUnion fun T ht => h.2.2.1 T ht.1).isClosed

theorem interior_charts : PlaneCharts H.B.p H.inside := by
  intro x hx
  obtain ⟨C,hC⟩ := H.charts x hx
  obtain ⟨U,hr,he⟩ := C.patch h
  exact ⟨U,by rw [hr,he]; exact hC⟩

theorem side_charts (w : ↥H.M) (z : D) (hz : z ∈ (H.side w).pts) :
    HalfCharts H.B.p H.inside (H.start w) (H.stop w) z := by
  obtain ⟨N,hn,C,hC⟩ := H.collar w z hz
  obtain ⟨U,hr,he⟩ := C.patch h
  exact ⟨N,hn,U,by rw [hr,he]; exact hC⟩

end
variable [t : TopologicalSpace D]

def model (h : H.B.Induced t) : TopModel R D where
  p := H.B.p
  continuous := h.2.1
  inside := H.inside
  charts := H.interior_charts h
  gap := H.gap
  finite := H.finite
  closed := H.closed_gap h
  tiles := H.B.tiles
  fin := H.B.fin
  cover := H.B.cover
  tile := fun T ht => ⟨h.2.2.1 T ht,H.B.injective T ht,H.B.convex T ht,H.tile T ht⟩
  meet := H.meet
  contact := by
    intro i j x he hi hj
    obtain ⟨c,d,F,Q,r,L,ht,hn⟩ := H.contact i j x he hi hj
    exact ⟨c,d,F,Q,r,L,ht,fun hx => (h.2.2.2 _ _).mpr (hn hx)⟩
  M := H.M
  boundary := H.boundary
  terminal := H.terminal
  original := H.original
  sites := H.sites
  start := H.start
  stop := H.stop
  side := fun w => ⟨(H.side w).pts,(H.side w).connected h,(H.side w).ends h,H.out w,
    H.side_charts h w⟩
  unmarked := H.unmarked
  outer := H.outer
  label := H.label
  unique := H.unique
  walk := H.walk
  polar := fun m => Classical.choice ((H.polar m).polar h)

theorem joined (h : H.B.Induced t) : (H.model h).Joined := by
  constructor
  · intro i hi
    exact (H.stack i hi).shell h
  · intro i j e
    obtain ⟨sub,ne,cv⟩ := H.shared i j e
    exact Sheets.connected_part (I := H.inside) h sub ne cv
  · intro i k j a b c
    obtain ⟨x,hx,hk,hi,hj⟩ := H.fork i k j a b c
    exact ⟨⟨x,hx⟩,hk,hi,hj⟩

omit [TopologicalSpace D] in
include H in
theorem realize : HasJoinedModel R := by
  obtain ⟨τ,h⟩ := H.B.induce
  exact ⟨D,τ,h.1,H.model h,H.joined h⟩

end Development
end GilbertPollak.Plane
end
end

/-! ## Identification -/
section
/-! Gluing by equality of planar coordinates on prescribed common faces. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set
open scoped Classical

/-- The diagonal entries are the closed tiles. Off-diagonal entries
prescribe which points of equally developed tiles are identified. The
relation is transitive at each developed point. -/
structure Identification (ι : Type) where
  seam : ι → ι → Set ℂ
  symm : ∀ i j z, z ∈ seam i j → z ∈ seam j i
  trans : ∀ i j k z, z ∈ seam i j → z ∈ seam j k → z ∈ seam i k
  closed : ∀ i j, IsClosed (seam i j)
  compact : ∀ i, IsCompact (seam i i)
  convex : ∀ i, Convex ℝ (seam i i)

namespace Identification
variable {ι : Type} (G : Identification ι)

/-- Store the exact class of incident tiles together with the coordinate.
This records multiple sheets without assuming any global injectivity. -/
def Point := {q : ℂ × Set ι // ∃ i, q.1 ∈ G.seam i i ∧ q.2 = {j | q.1 ∈ G.seam i j}}

def pos (x : G.Point) : ℂ := x.val.1
def part (i : ι) : Set G.Point := {x | i ∈ x.val.2}

def lift (i : ι) (z : ℂ) (h : z ∈ G.seam i i) : G.Point :=
  ⟨(z,{j | z ∈ G.seam i j}),i,h,rfl⟩

theorem mem (i : ι) (z : ℂ) (h : z ∈ G.seam i i) : G.lift i z h ∈ G.part i := h

theorem cover (x : G.Point) : ∃ i, x ∈ G.part i := by
  obtain ⟨i,hi,he⟩ := x.property
  exact ⟨i,show i ∈ x.val.2 by rw [he]; exact hi⟩

theorem incident {i : ι} {x : G.Point} (hi : x ∈ G.part i) :
    x.val.2 = {j | G.pos x ∈ G.seam i j} := by
  obtain ⟨k,_,he⟩ := x.property
  change i ∈ x.val.2 at hi
  rw [he] at hi ⊢
  ext j
  exact ⟨fun h => G.trans _ _ _ _ (G.symm _ _ _ hi) h,fun h => G.trans _ _ _ _ hi h⟩

theorem intersection (i j : ι) : G.pos '' (G.part i ∩ G.part j) = G.seam i j := by
  ext z
  constructor
  · rintro ⟨x,⟨hi,hj⟩,rfl⟩
    change j ∈ x.val.2 at hj
    rw [G.incident hi] at hj
    exact hj
  · intro h
    have hi := G.trans _ _ _ _ h (G.symm _ _ _ h)
    exact ⟨G.lift i z hi,⟨G.mem i z hi,h⟩,rfl⟩

theorem image (i : ι) : G.pos '' G.part i = G.seam i i := by
  simpa only [inter_self] using G.intersection i i

theorem injective (i : ι) : InjOn G.pos (G.part i) := by
  intro x hx y hy he
  apply Subtype.ext
  exact Prod.ext he (by rw [G.incident hx,G.incident hy,he])

theorem equal_iff {i j : ι} {z : ℂ} (hi : z ∈ G.seam i i) (hj : z ∈ G.seam j j) :
    G.lift i z hi = G.lift j z hj ↔ z ∈ G.seam i j := by
  constructor
  · intro he
    have h := G.mem j z hj
    rw [← he] at h
    exact h
  · intro h
    exact G.injective j h (G.mem j z hj) rfl

variable [Finite ι]

def sheets : Sheets G.Point where
  p := G.pos
  tiles := range G.part
  fin := finite_range _
  cover := by
    intro x
    obtain ⟨i,hi⟩ := G.cover x
    exact ⟨_,mem_range_self i,hi⟩
  compact := by
    rintro _ ⟨i,rfl⟩
    rw [G.image]
    exact G.compact i
  injective := by
    rintro _ ⟨i,rfl⟩
    exact G.injective i
  convex := by
    rintro _ ⟨i,rfl⟩
    rw [G.image]
    exact G.convex i
  closed := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [G.intersection]
    exact G.closed i j

theorem adjacent (x y : G.Point) :
    G.sheets.Near x y ↔ ∃ i, x ∈ G.part i ∧ y ∈ G.part i := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hx,hy⟩
    exact ⟨i,hx,hy⟩
  · rintro ⟨i,hx,hy⟩
    exact ⟨_,mem_range_self i,hx,hy⟩

end Identification
end GilbertPollak.Plane

/-! Numbering the triangles of one cap. The current edge runs from
slot j to slot i. The next triangle removes either i or j from the
remaining interval. Exposed terminal copies have their own slots. -/
namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical

abbrev Face := ℕ × ℕ × ℕ

inductive Ears (p : ℕ → ℂ) : ℕ → ℕ → List Face → Prop
  | triangle (i : ℕ) (turn : 0 < area (p (i+2)) (p i) (p (i+1))) :
      Ears p i (i+2) [(i,i+1,i+2)]
  | low {i j : ℕ} {F : List Face} (turn : 0 < area (p j) (p i) (p (i+1)))
      (rest : Ears p (i+1) j F) : Ears p i j ((i,i+1,j)::F)
  | high {i j : ℕ} {F : List Face} (turn : 0 < area (p (j+1)) (p i) (p j))
      (rest : Ears p i j F) : Ears p i (j+1) ((i,j,j+1)::F)

variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {S : Set ℂ}
  {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

theorem Ears.length (h : Ears p i j F) : i + F.length + 1 = j ∧ i + 2 ≤ j := by
  induction h with
  | triangle => exact ⟨rfl,le_rfl⟩
  | low _ _ ih =>
    rw [List.length_cons]
    omega
  | high _ _ ih =>
    rw [List.length_cons]
    omega

theorem Ears.faces (h : Ears p i j F) :
    ∀ q ∈ F, i ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ j ∧
      0 < area (p q.1) (p q.2.1) (p q.2.2) := by
  induction h with
  | triangle i ht =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [cycle] at ht
    exact ⟨le_rfl,by simp,by simp,le_rfl,ht⟩
  | @low i j F ht rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [cycle] at ht
      have := rest.length.2
      exact ⟨le_rfl,by simp,by dsimp; omega,le_rfl,ht⟩
    exact ⟨(Nat.le_succ i).trans (ih _ hm).1,(ih _ hm).2⟩
  | @high i j F ht rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [cycle] at ht
      have := rest.length.2
      exact ⟨le_rfl,by dsimp; omega,by simp,le_rfl,ht⟩
    obtain ⟨a,b,c,d,e⟩ := ih _ hm
    exact ⟨a,b,c,d.trans (Nat.le_succ _),e⟩

/-- Registration on both sides. The bank goes from the high slot
through the low slot to t. The exterior list runs backwards from the
high slot to t. The two registrations agree at t. -/
def Register (p : ℕ → ℂ) (i j : ℕ) (a b : ℂ) (L K : List ℂ) : Prop :=
  j = i + L.length + K.length ∧
    (∀ n x, (b::L)[n]? = some x → p (i+n) = x) ∧
    (∀ n x, (a::K)[n]? = some x → p (j-n) = x)

theorem Register.first (h : Register p i j a b L K) : p j = a ∧ p i = b :=
  ⟨h.2.2 0 _ rfl,h.2.1 0 _ rfl⟩

def Triangulation.labels {a b t : ℂ} {L K : List ℂ} (T : Triangulation P a b L t K) :
    ℕ → ℕ → List Face :=
  match T with
  | .triangle _ => fun i j => [(i,i+1,j)]
  | .loop _ => fun i j => [(i,i+1,j)]
  | .clip _ rest => fun i j => (i,i+1,j) :: rest.labels (i+1) j
  | .insert _ _ _ rest => fun i j => (i,j-1,j) :: rest.labels i (j-1)

/-- Counting from both ends of the bank avoids any test of equality
between developed positions. -/
theorem Triangulation.indexed (T : Triangulation P a b L t K) (h : Register p i j a b L K) :
    Ears p i j (T.labels i j) := by
  induction T generalizing i j with
  | @triangle a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    subst j
    exact Ears.triangle i (by rw [h.first.1,h.first.2,hc]; exact ht)
  | @loop a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    subst j
    exact Ears.triangle i (by rw [h.first.1,h.first.2,hc]; exact ht)
  | @clip a b c t K L ht _ ih =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have hh : Register p (i+1) j a c L K := by
      refine ⟨?_,?_,h.2.2⟩
      · have := h.1
        rw [List.length_cons] at this
        omega
      intro n x hn
      rw [show i+1+n = i+(n+1) by omega]
      exact h.2.1 (n+1) x (by simpa using hn)
    exact Ears.low (by rw [h.first.1,h.first.2,hc]; exact ht) (ih hh)
  | @insert a b c z t K L _ _ hz _ ih =>
    have len := h.1
    simp only [List.length_cons] at len
    cases j with
    | zero => omega
    | succ j =>
      have he : p j = z := by simpa using (h.2.2 1 z rfl)
      have hh : Register p i j z b (c::L) K := by
        refine ⟨by rw [List.length_cons]; omega,h.2.1,?_⟩
        intro n x hn
        rw [show j-n = j+1-(n+1) by omega]
        exact h.2.2 (n+1) x (by simpa using hn)
      exact Ears.high (by rw [h.first.1,h.first.2,he]; exact hz.1) (ih hh)

end GilbertPollak.Plane.Gap

namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical
variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {S : Set ℂ}
  {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

private theorem stop_of_trail (h : Trail S P a b L t) : (b::L).getLast? = some t := by
  induction h with
  | last => rfl
  | step _ _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem register_exists (bank : Trail S P a b L t) (outer : (a::K).getLast? = some t) :
    ∃ p, Register p 0 (L.length + K.length) a b L K := by
  let j := L.length + K.length
  let p (i : ℕ) := if i ≤ L.length then ((b::L)[i]?).getD t else ((a::K)[j-i]?).getD t
  refine ⟨p,by simp,?_,?_⟩
  · intro n x hn
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hn
    simp only [List.length_cons] at h
    rw [zero_add]
    unfold p
    rw [ite_eq_left (Nat.le_of_lt_succ h),hn]
    rfl
  · intro n x hn
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hn
    simp only [List.length_cons] at h
    change p (j-n) = x
    unfold p
    have hj : j = L.length + K.length := rfl
    split
    · have h₁ := stop_of_trail bank
      rw [List.getLast?_eq_getElem?,List.length_cons,Nat.add_sub_cancel] at h₁ outer
      rw [show j-n = L.length by omega,h₁]
      rw [show n = K.length by omega,outer] at hn
      exact Option.some.inj hn
    · rw [show j-(j-n) = n by omega,hn]
      rfl

/-- Directed triangle sides. An internal side will occur exactly once
in each direction. The only unpaired sides are on the perimeter. -/
def darts : List Face → List (ℕ × ℕ)
  | [] => []
  | (x,y,z)::F => (x,y)::(y,z)::(z,x)::darts F

def Border (i j x y : ℕ) : Prop :=
  (i ≤ x ∧ y = x+1 ∧ y ≤ j) ∨ (x = j ∧ y = i)

theorem Ears.limits (h : Ears p i j F) :
    ∀ x y, (x,y) ∈ darts F → i ≤ x ∧ x ≤ j ∧ i ≤ y ∧ y ≤ j ∧ x ≠ y := by
  induction h with
  | triangle =>
    intro x y he
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with h|h|h|h
    · omega
    · omega
    · omega
    · cases h
  | low _ rest ih | high _ rest ih =>
    intro x y he
    have := rest.length.2
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with h|h|h|h
    · omega
    · omega
    · omega
    · have := ih x y h
      omega

theorem Ears.no_reverse (h : Ears p i j F) : (i,j) ∉ darts F := by
  induction h with
  | triangle => simp [darts]
  | low _ rest _ | high _ rest _ =>
    have := rest.length.2
    intro he
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with he|he|he|he
    · omega
    · omega
    · omega
    · have := rest.limits _ _ he
      omega

theorem Ears.unique (h : Ears p i j F) : (darts F).Nodup := by
  induction h with
  | triangle => simp [darts]
  | @low i j F _ rest ih =>
    have hj := rest.length.2
    have h₁ : (i,i+1) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    have h₂ : (j,i) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    simp [darts,h₁,h₂,rest.no_reverse,ih]
    omega
  | @high i j F _ rest ih =>
    have hj := rest.length.2
    have h₁ : (j,j+1) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    have h₂ : (j+1,i) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    simp [darts,h₁,h₂,rest.no_reverse,ih]
    omega

end GilbertPollak.Plane.Gap

namespace GilbertPollak.Plane.Gap
open scoped Classical
variable {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

set_option maxHeartbeats 1000000 in
theorem Ears.perimeter (h : Ears p i j F) (x y : ℕ) :
    (x,y) ∈ darts F ∧ (y,x) ∉ darts F ↔ Border i j x y := by
  induction h generalizing x y with
  | triangle =>
    simp [darts,Border]
    omega
  | @low i j F _ rest ih | @high i j F _ rest ih =>
    have len := rest.length.2
    have h₁ := rest.limits x y
    have h₂ := rest.limits y x
    have ij := ih x y
    have ji := ih y x
    by_cases hx : (x,y) ∈ darts F <;> by_cases hy : (y,x) ∈ darts F <;>
      simp [darts,hx,hy,Border] at ij ji h₁ h₂ ⊢ <;> omega

end GilbertPollak.Plane.Gap

namespace GilbertPollak.Plane.Gap
open scoped Classical
variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

/-- Read off the actual triangles at the given slot, cyclically rotated
so that the slot is the middle vertex. -/
def star (p : ℕ → ℂ) (k : ℕ) : List Face → List (ℂ × ℂ × ℂ)
  | [] => []
  | (x,y,z)::F =>
      if k = x then (p z,p x,p y) :: star p k F
      else if k = y then (p x,p y,p z) :: star p k F
      else if k = z then (p y,p z,p x) :: star p k F
      else star p k F

private theorem before (h : Ears p i j F) {k : ℕ} (hk : k < i) : star p k F = [] := by
  induction h with
  | @triangle i _ =>
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  | @low i j F _ rest ih =>
    have := rest.length.2
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih (by omega)
  | @high i j F _ rest ih =>
    have := rest.length.2
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih hk

/-- Connect the algebraic fan certificate to the list of numbered
triangles, including when a repeated exposed mark is present. -/
theorem Triangulation.star_eq (T : Triangulation P a b L t K) (h : Register p i j a b L K)
    (n : ℕ) (hn : n < L.length) :
    star p (i+n) (T.labels i j) = T.incident n := by
  induction T generalizing i j n with
  | @triangle a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have en : n = 0 := by simp at hn; omega
    subst n
    simp [labels,incident,star,h.first.1,h.first.2,hc]
  | @loop a b c ht =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl|rfl <;>
      simp [labels,incident,star,h.first.1,h.first.2,hc]
  | @clip a b c t K L ht rest ih =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have len := h.1
    rw [List.length_cons] at hn len
    have hh : Register p (i+1) j a c L K := by
      refine ⟨by omega,?_,h.2.2⟩
      intro m x hm
      rw [show i+1+m = i+(m+1) by omega]
      exact h.2.1 (m+1) x (by simpa using hm)
    match n with
    | 0 =>
      have skip := before (rest.indexed hh) (Nat.lt_succ_self i)
      simp [star,labels,incident,skip,h.first.1,h.first.2,hc]
    | 1 =>
      have hi := ih hh 0 (by omega)
      simp [star,labels,incident,h.first.1,h.first.2,hc] at hi ⊢
      exact hi
    | n+2 =>
      rw [labels,star,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      rw [show i + (n+2) = i+1+(n+1) by omega]
      exact ih hh (n+1) (by omega)
  | @insert a b c z t K L _ _ hz rest ih =>
    have len := h.1
    simp only [List.length_cons] at len hn
    cases j with
    | zero => omega
    | succ j =>
      have he : p j = z := by simpa using (h.2.2 1 z rfl)
      have hh : Register p i j z b (c::L) K := by
        refine ⟨by rw [List.length_cons]; omega,h.2.1,?_⟩
        intro m x hm
        rw [show j-m = j+1-(m+1) by omega]
        exact h.2.2 (m+1) x (by simpa using hm)
      have hi := ih hh n hn
      cases n with
      | zero => simp [labels,incident,star,h.first.1,h.first.2,he] at hi ⊢; exact hi
      | succ n =>
        rw [labels,star,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        exact hi

end GilbertPollak.Plane.Gap


/-! It suffices to give the elementary closed pairs of faces. Taking
the equivalence relation generated at each coordinate preserves
closedness, by testing all cuts in the finite set of tile indices. -/
namespace GilbertPollak.Plane
open Set
open scoped Classical

structure Pasting (ι : Type) where
  tile : ι → Set ℂ
  compact : ∀ i, IsCompact (tile i)
  convex : ∀ i, Convex ℝ (tile i)
  pair : ι → ι → Set ℂ
  symm : ∀ i j z, z ∈ pair i j → z ∈ pair j i
  sub : ∀ i j, pair i j ⊆ tile i
  closed : ∀ i j, IsClosed (pair i j)

namespace Pasting
variable {ι : Type} (G : Pasting ι)

def Linked (z : ℂ) (i j : ι) : Prop :=
  ∀ U : Set ι, i ∈ U → j ∉ U → ∃ k ∈ U, ∃ l ∉ U, z ∈ G.pair k l

variable {i j k : ι} {z : ℂ}

theorem linked_symm (h : G.Linked z i j) : G.Linked z j i := by
  intro U hj hi
  obtain ⟨r,hr,s,hs,hp⟩ := h Uᶜ hi (fun hh => hh hj)
  exact ⟨s,not_not.mp hs,r,hr,G.symm _ _ _ hp⟩

theorem linked_trans (h : G.Linked z i j) (g : G.Linked z j k) : G.Linked z i k := by
  intro U hi hk
  by_cases hj : j ∈ U
  · exact g U hj hk
  · exact h U hi hj

theorem linked_iff :
    G.Linked z i j ↔ Relation.ReflTransGen (fun r s => z ∈ G.pair r s) i j := by
  constructor
  · intro h
    let U := {r | Relation.ReflTransGen (fun r s => z ∈ G.pair r s) i r}
    by_contra hn
    obtain ⟨k,hk,l,hl,hp⟩ := h U .refl hn
    exact hl (Relation.ReflTransGen.tail hk hp)
  · intro h
    induction h with
    | refl => exact fun _ hi hn => False.elim (hn hi)
    | tail _ hp ih => exact G.linked_trans ih (fun _ hx hy => ⟨_,hx,_,hy,hp⟩)

variable [Finite ι]

theorem linked_closed (i j : ι) : IsClosed {z | G.Linked z i j} := by
  let C := {U : Set ι // i ∈ U ∧ j ∉ U}
  let A (U : C) := {e : ι × ι // e.1 ∈ U.val ∧ e.2 ∉ U.val}
  have eq : {z | G.Linked z i j} =
      ⋂ U : C, ⋃ e : A U, G.pair e.val.1 e.val.2 := by
    ext z
    constructor
    · intro h
      refine mem_iInter.mpr fun U => ?_
      obtain ⟨r,hr,s,hs,hp⟩ := h U.val U.property.1 U.property.2
      exact mem_iUnion.mpr ⟨⟨(r,s),hr,hs⟩,hp⟩
    · intro h U hi hj
      obtain ⟨e,he⟩ := mem_iUnion.mp (mem_iInter.mp h ⟨U,hi,hj⟩)
      exact ⟨_,e.property.1,_,e.property.2,he⟩
  rw [eq]
  exact isClosed_iInter fun U => isClosed_iUnion_of_finite fun e => G.closed _ _

def glue : Identification ι where
  seam i j := G.tile i ∩ G.tile j ∩ {z | G.Linked z i j}
  symm _ _ _ h := ⟨⟨h.1.2,h.1.1⟩,G.linked_symm h.2⟩
  trans _ _ _ _ h g := ⟨⟨h.1.1,g.1.2⟩,G.linked_trans h.2 g.2⟩
  closed i j := ((G.compact i).isClosed.inter (G.compact j).isClosed).inter (G.linked_closed i j)
  compact i := ((G.compact i).inter_right (G.compact i).isClosed).inter_right (G.linked_closed i i)
  convex i := by
    have e : G.tile i ∩ G.tile i ∩ {z | G.Linked z i i} = G.tile i :=
      Set.ext fun _ => ⟨fun h => h.1.1,fun h => ⟨⟨h,h⟩,fun _ hi hn => False.elim (hn hi)⟩⟩
    rw [e]
    exact G.convex i

theorem glued_pair (h : z ∈ G.pair i j) : z ∈ G.glue.seam i j :=
  ⟨⟨G.sub i j h,G.sub j i (G.symm _ _ _ h)⟩,fun _ hi hj => ⟨i,hi,j,hj,h⟩⟩

theorem glued_tile (i : ι) : G.glue.seam i i = G.tile i :=
  Set.ext fun _ => ⟨fun h => h.1.1,fun h => ⟨⟨h,h⟩,fun _ hi hn => False.elim (hn hi)⟩⟩

end Pasting
end GilbertPollak.Plane
end
end
