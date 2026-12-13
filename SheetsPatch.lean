import Sheets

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

#print axioms GilbertPollak.Plane.Sheets.Window.continuous
#print axioms GilbertPollak.Plane.Sheets.Window.image_mem_nhds
#print axioms GilbertPollak.Plane.Sheets.Window.patch
