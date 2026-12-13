import BoundaryArc

/-!
Incidence of a face with a boundary arc.

The interior part of a small intrinsic ball centered on a side is a
connected open half-disk. Its component in U is therefore unique.
Overlapping collars propagate that component along the entire arc,
including limit points of the arc in the closure of the component.
-/

set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] {A : Atlas D} {U : Set D} {p q z : D}

/-- The inward part of every sufficiently small ball at a side point
is nonempty and connected. -/
theorem SideChart.connected_half_ball (C : A.SideChart z)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ C.r) :
    IsConnected (ball z r ∩ {w | A.inside w}) := by
  let T := ball (0 : ℂ) r ∩ {w | 0 < C.N w}
  have hc : Convex ℝ T :=
    (convex_ball _ _).inter (convex_halfSpace_gt C.N.toLinearMap.isLinear 0)
  have hn : T.Nonempty := by
    have ho : IsOpen (C.N '' ball (0 : ℂ) r) :=
      C.N.isOpenMap_of_ne_zero C.nonzero _ isOpen_ball
    have hzero : (0 : ℝ) ∈ C.N '' ball (0 : ℂ) r := ⟨0, mem_ball_self hr, map_zero _⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hzero)
    have hmem : δ / 2 ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    obtain ⟨w, hw, he⟩ := hsub hmem
    exact ⟨w, hw, (half_pos hδ).trans_eq he.symm⟩
  have hsub : T ⊆ halfDisk C.N C.r :=
    fun w hw => ⟨ball_subset_ball hle hw.1, (show 0 < C.N w from hw.2).le⟩
  have hdist (w : ℂ) (hw : w ∈ halfDisk C.N C.r) : dist (C.lift w) z = dist w 0 := by
    have h0 : (0 : ℂ) ∈ halfDisk C.N C.r := ⟨mem_ball_self C.pos, (map_zero C.N).ge⟩
    simpa only [C.center] using C.iso _ hw 0 h0
  have himage : C.lift '' T = ball z r ∩ {w | A.inside w} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, (C.inside _ (hsub hw)).mpr hw.2⟩
      rw [mem_ball, hdist _ (hsub hw)]
      exact hw.1
    · rintro ⟨hy, hi⟩
      obtain ⟨hw, he⟩ := C.coordinates (ball_subset_ball hle hy)
      refine ⟨_, ⟨?_, ?_⟩, he⟩
      · rw [mem_ball, ← hdist _ hw, he]
        exact hy
      · apply (C.inside _ hw).mp
        rwa [he]
  rw [← himage]
  exact (hc.isConnected hn).image C.lift (C.continuous.mono hsub)

theorem SideChart.near_inside (C : A.SideChart z) (r : ℝ) (hr : 0 < r) :
    ∃ w ∈ ball z r, A.inside w := by
  obtain ⟨w, hw, hi⟩ :=
    (C.connected_half_ball (lt_min hr C.pos) (min_le_right _ _)).nonempty
  exact ⟨w, ball_subset_ball (min_le_left _ _) hw, hi⟩

private def adjacentAt (A : Atlas D) (z : D) (B : Region U) : Prop :=
  ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ B.pts

private theorem adjacent_exists (C : A.SideChart z)
    (hu : ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    ∃ B : Region U, adjacentAt A z B := by
  obtain ⟨r, hr, h⟩ := hu
  let s := min r C.r
  have hs : 0 < s := lt_min hr C.pos
  have hc := C.connected_half_ball hs (min_le_right _ _)
  have hsub : ball z s ∩ {w | A.inside w} ⊆ U :=
    fun w hw => h w (ball_subset_ball (min_le_left _ _) hw.1) hw.2
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨Region.atPoint (hsub hx), s, hs, ?_⟩
  intro w hw hi
  exact hc.isPreconnected.subset_connectedComponentIn hx hsub ⟨hw, hi⟩

private theorem adjacent_unique (C : A.SideChart z)
    {B E : Region U} (hb : adjacentAt A z B) (he : adjacentAt A z E) : B = E := by
  obtain ⟨b, hb, hB⟩ := hb
  obtain ⟨e, he, hE⟩ := he
  obtain ⟨w, hw, hi⟩ := C.near_inside _ (lt_min hb he)
  have h₁ := hB w (ball_subset_ball (min_le_left _ _) hw) hi
  have h₂ := hE w (ball_subset_ball (min_le_right _ _) hw) hi
  have hu := B.subset h₁
  exact (Region.eq_of_mem h₁ hu).symm.trans (Region.eq_of_mem h₂ hu)

/-- The locally determined component cannot change along a connected
open boundary arc. No openness assumption on U is needed. -/
private theorem arc_component (s : A.Arc p q)
    (around : ∀ z ∈ s.side, ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    ∃ B : Region U, ∀ z ∈ s.side, adjacentAt A z B := by
  have chart (w : D) (hw : w ∈ s.side) : Nonempty (A.SideChart w) := by
    obtain ⟨_, _, ⟨C, _⟩, _⟩ := s.collar w hw
    exact ⟨C⟩
  have local_component (w : D) (hw : w ∈ s.side) : ∃ B : Region U, adjacentAt A w B := by
    obtain ⟨C⟩ := chart w hw
    exact adjacent_exists C (around w hw)
  obtain ⟨x, hx⟩ := s.connected.nonempty
  obtain ⟨B, hB⟩ := local_component x hx
  refine ⟨B, ?_⟩
  intro y hy
  have equiv : adjacentAt A x B ↔ adjacentAt A y B := by
    refine s.connected.isPreconnected.induction₂
      (fun z w => adjacentAt A z B ↔ adjacentAt A w B) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
    intro z hz
    obtain ⟨C⟩ := chart z hz
    obtain ⟨E, hE⟩ := local_component z hz
    obtain ⟨r, hr, hnear⟩ := hE
    have hzE : adjacentAt A z E := ⟨r, hr, hnear⟩
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r / 2, half_pos hr, ?_⟩
    rintro w ⟨hw, hwside⟩
    have hwE : adjacentAt A w E := by
      refine ⟨r / 2, half_pos hr, ?_⟩
      intro v hv hi
      apply hnear v _ hi
      exact (dist_triangle v w z).trans_lt
        (by linarith [mem_ball.mp hv, mem_ball.mp hw])
    constructor
    · intro hzB
      exact (adjacent_unique C hzE hzB) ▸ hwE
    · intro hwB
      obtain ⟨C'⟩ := chart w hwside
      exact (adjacent_unique C' hwE hwB) ▸ hzE
  exact equiv.mp hB

/-- A boundary arc with a free interior collar in U is incident to one
component of U. This component approaches the side from its left,
and its closure contains both endpoint marks. -/
theorem arc_bank (A : Atlas D) {U : Set D} {p q : D} (s : A.Arc p q)
    (around : ∀ z ∈ s.side, ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    Nonempty (A.ArcBank s U) := by
  obtain ⟨B, hB⟩ := arc_component s around
  have approach (z : D) (hz : z ∈ s.side) (r : ℝ) (hr : 0 < r) :
      ∃ x ∈ B.pts, dist x z < r ∧ A.LeftAt p q x := by
    obtain ⟨b, hb, hnear⟩ := hB z hz
    obtain ⟨e, he, ⟨C, _⟩, hleft⟩ := s.collar z hz
    obtain ⟨x, hx, hi⟩ := C.near_inside _ (lt_min hr (lt_min hb he))
    obtain ⟨hr', hbe⟩ := lt_min_iff.mp (mem_ball.mp hx)
    obtain ⟨hb', he'⟩ := lt_min_iff.mp hbe
    exact ⟨x, hnear _ hb' hi, hr', hleft _ he' hi⟩
  have hs : s.side ⊆ closure B.pts := by
    intro z hz
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨x, hx, hd, _⟩ := approach z hz r hr
    exact ⟨x, hx, by rwa [dist_comm]⟩
  have hcl := closure_minimal hs isClosed_closure
  exact ⟨⟨B, hcl s.ends.1, hcl s.ends.2, hB, approach⟩⟩

/-- Two witnesses to side incidence necessarily select the same face. -/
theorem ArcBank.cell_unique {s : A.Arc p q} (B E : A.ArcBank s U) : B.cell = E.cell := by
  obtain ⟨x, hx⟩ := s.connected.nonempty
  obtain ⟨_, _, ⟨C, _⟩, _⟩ := s.collar x hx
  exact adjacent_unique C (B.collared x hx) (E.collared x hx)

end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.SideChart.connected_half_ball
#print axioms GilbertPollak.Plane.Atlas.arc_bank
#print axioms GilbertPollak.Plane.Atlas.ArcBank.cell_unique
