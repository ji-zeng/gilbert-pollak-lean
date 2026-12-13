import Wall
import Crease
import Mathlib.Analysis.Convex.PathConnected

/-!
Paths in the components of an open subset of the interior of a flat disk.
All path-connected neighborhoods are obtained from interior charts. In
particular, the joining construction across a common wall stays in the
interior and needs no hypotheses about boundary neighborhoods.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

variable {D : Type*} [MetricSpace D] (A : Atlas D) {U : Set D}

/-- Every neighborhood of an interior point contains an open
path-connected neighborhood on one sheet of the development. -/
private theorem chart_neighborhood {x : D} (hx : A.inside x)
    {S : Set D} (ho : IsOpen S) (hs : x ∈ S) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ IsPathConnected V := by
  obtain ⟨C⟩ := A.devChart x hx
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp ho x hs
  let r := min C.r d
  have hr : 0 < r := lt_min C.pos hd
  let B := ball (A.dev x) r
  have hB : B ⊆ ball (A.dev x) C.r := ball_subset_ball (min_le_left _ _)
  have hcenter : A.dev x ∈ B := mem_ball_self hr
  have hpath : IsPathConnected B :=
    (convex_ball _ _).isPathConnected ⟨_, hcenter⟩
  refine ⟨C.lift '' B, C.open_image hB isOpen_ball, ⟨_, hcenter, C.center⟩, ?_,
    hpath.image' (C.continuous.mono hB)⟩
  rintro _ ⟨z, hz, rfl⟩
  apply hsub
  rw [mem_ball, ← C.iso _ (C.lift_mem z (hB hz)) _ (mem_ball_self C.pos),
    C.dev_lift _ (hB hz)]
  exact (mem_ball.mp hz).trans_le (min_le_right _ _)

/-- The connected components of an open set contained in the interior
are themselves open in the intrinsic metric. -/
theorem region_open (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) : IsOpen C.pts := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hu := C.subset hx
  obtain ⟨V, hv, hxv, hsub, hp⟩ := A.chart_neighborhood (hi hu) ho hu
  refine Filter.mem_of_superset (hv.mem_nhds hxv) ?_
  rw [← Region.eq_of_mem hx hu]
  exact hp.isConnected.isPreconnected.subset_connectedComponentIn hxv hsub

/-- Path connectivity is a local equivalence relation here. Propagate
it on the preconnected region using open neighborhoods inside it. -/
private theorem region_joined (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) {x y : D} (hx : x ∈ C.pts) (hy : y ∈ C.pts) :
    JoinedIn C.pts x y := by
  refine C.pre.induction₂ (JoinedIn C.pts) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨V, hv, hzv, hsub, hp⟩ :=
    A.chart_neighborhood (hi (C.subset hz)) (A.region_open ho hi C) hz
  refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hzv)) ?_
  intro w hw
  exact (hp.joinedIn z hzv w hw).mono hsub

private theorem real_path {S : Set D} {x y : D} (h : JoinedIn S x y) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t, c t ∈ S := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one, ?_⟩
  rw [← range_subset_iff, p.extend_range]
  exact range_subset_iff.mpr hp

/-- A path in a single region, extended constantly outside the unit interval. -/
theorem region_path (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) {x y : D} (hx : x ∈ C.pts) (hy : y ∈ C.pts) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t, c t ∈ C.pts :=
  real_path (A.region_joined ho hi C hx hy)

/-- A small neighborhood around the common point meets both regions.
Join the two chosen points there and concatenate with paths in the regions. -/
theorem region_bridge (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C K : Region U) {o : D} (hc : o ∈ closure C.pts) (hk : o ∈ closure K.pts)
    (hoi : A.inside o) (hb : o ∈ interior (closure C.pts ∪ closure K.pts))
    {x y : D} (hx : x ∈ C.pts) (hy : y ∈ K.pts) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ t, A.inside (c t) ∧ c t ∈ interior (closure C.pts ∪ closure K.pts) := by
  let S := {z | A.inside z} ∩ interior (closure C.pts ∪ closure K.pts)
  have hS : IsOpen S := A.interior_open.inter isOpen_interior
  have hC : C.pts ⊆ S := subset_inter (C.subset.trans hi)
    (interior_maximal (subset_closure.trans subset_union_left) (A.region_open ho hi C))
  have hK : K.pts ⊆ S := subset_inter (K.subset.trans hi)
    (interior_maximal (subset_closure.trans subset_union_right) (A.region_open ho hi K))
  obtain ⟨V, hv, hov, hsub, hp⟩ := A.chart_neighborhood hoi hS ⟨hoi, hb⟩
  obtain ⟨a, hav, hac⟩ := mem_closure_iff.mp hc V hv hov
  obtain ⟨b, hbv, hbk⟩ := mem_closure_iff.mp hk V hv hov
  have hxa := (A.region_joined ho hi C hx hac).mono hC
  have hab := (hp.joinedIn a hav b hbv).mono hsub
  have hby := (A.region_joined ho hi K hbk hy).mono hK
  exact real_path ((hxa.trans hab).trans hby)

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.region_open
#print axioms GilbertPollak.Plane.Atlas.region_path
#print axioms GilbertPollak.Plane.Atlas.region_bridge
