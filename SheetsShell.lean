import Sheets
import Shell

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

#print axioms GilbertPollak.Plane.Sheets.embedding_part
#print axioms GilbertPollak.Plane.Sheets.connected_part
#print axioms GilbertPollak.Plane.Sheets.Stack.shell
