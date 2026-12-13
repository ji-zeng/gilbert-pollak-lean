import Sheets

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

#print axioms GilbertPollak.Plane.Sheets.induce
