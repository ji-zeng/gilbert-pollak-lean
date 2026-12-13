import BoundaryArc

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
#print axioms GilbertPollak.Plane.Patch.shrink
#print axioms GilbertPollak.Plane.PlaneCharts.atlas
#print axioms GilbertPollak.Plane.HalfCharts.collar
