import Cocycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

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

#print axioms GilbertPollak.Plane.Shell.closed
#print axioms GilbertPollak.Plane.Shell.connected
#print axioms GilbertPollak.Plane.Shell.lift_on
#print axioms GilbertPollak.Plane.Shell.lift
