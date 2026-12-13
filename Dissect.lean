import Chopping
import Subdivision

/-! Cut a physical surface simultaneously along any finite compatible
family, including the empty family. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W E : Type} [Fintype W] [Fintype E] {M : Finset D} {rim : Rim B M}

namespace Arrangement
variable {H : Outline rim W} (J : Arrangement H E)

def cells : Region J.U ⊕ W → Set D := Sum.elim Region.pts (fun _ => ∅)

def anchors : Region J.U ⊕ W → D :=
  Sum.elim J.point fun w => (J.anchor_exists w).choose

theorem anchors_mem (w : W) : J.anchors (.inr w) ∈ (J.edge w).cell.pts :=
  (J.anchor_exists w).choose_spec.1

theorem join_side (w : W) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = J.point (J.edge w).cell ∧
      c 1 = J.anchors (.inr w) ∧ ∀ t, A.inside (c t) ∧
        c t ∈ interior (closure (J.edge w).cell.pts ∪ closure (∅ : Set D)) := by
  let C := (J.edge w).cell
  obtain ⟨c,hc,h₀,h₁,h⟩ :=
    A.region_path J.ho J.hi C (J.pt C) (J.anchors_mem w)
  refine ⟨c,hc,h₀,h₁,fun t => ⟨J.hi (C.subset (h t)),?_⟩⟩
  apply interior_maximal _ (A.region_open J.ho J.hi C) (h t)
  exact fun _ hx => Or.inl (subset_closure hx)

theorem join_wall (e : E) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = J.point (J.bank e).left ∧
      c 1 = J.point (J.bank e).right ∧ ∀ t, A.inside (c t) ∧
        c t ∈ interior (closure (J.bank e).left.pts ∪ closure (J.bank e).right.pts) := by
  obtain ⟨o,ho,_⟩ := (J.bank e).mid
  exact A.region_bridge J.ho J.hi _ _ ((J.bank e).lc ho) ((J.bank e).rc ho)
    (A.wall_inside (J.wall e) ho) ((J.bank e).join ho) (J.pt _) (J.pt _)

def cut : Cut rim (⋃ e, J.S e) (Region J.U ⊕ W) (E ⊕ W) where
  G := J.system.network (fun x => A.dev x)
  marks := rfl
  length := fun _ _ => rfl
  inc := by
    let : Nonempty (Region J.U) := ⟨(J.edge (Classical.choice H.existsSide)).cell⟩
    exact J.system.incidence _
  tree := J.system.tree _
  cell := J.cells
  op := by
    rintro (C|w)
    · exact A.region_open J.ho J.hi C
    · exact isOpen_empty
  connected := by
    rintro (C|w)
    · exact C.pre
    · exact isPreconnected_empty
  inward := by
    rintro (C|w) x hx
    · exact J.hi (C.subset hx)
    · exact False.elim hx
  avoids := by
    rintro (C|w) x hx
    · exact (C.subset hx).2
    · exact False.elim hx
  anchor := J.anchors
  inside := by
    rintro (C|w)
    · exact J.hi (C.subset (J.pt C))
    · exact J.hi ((J.edge w).cell.subset (J.anchors_mem w))
  inner := by
    rintro (C|w) h
    · exact J.pt C
    · exact False.elim (h ⟨H.label w,rfl⟩)
  outer := by
    rintro (C|w) i h
    · exact False.elim h
    · change H.label w = i at h
      subst i
      exact ⟨(J.anchor_exists w).choose_spec.2.1,rfl,(J.anchor_exists w).choose_spec.2.2.1⟩
  path := by
    rintro f g ⟨e,_,rfl,rfl⟩
    cases e with
    | inl e => exact J.join_wall e
    | inr w => exact J.join_side w
  edges := by
    rintro (e|w) _
    · obtain ⟨o,ho,hm⟩ := (J.bank e).mid
      exact ⟨(J.bank e).lp,(J.bank e).lq,Or.inl ⟨(J.bank e).rp,(J.bank e).rq,
        o,(J.bank e).rc ho,A.wall_inside (J.wall e) ho,hm⟩⟩
    · exact ⟨(J.edge w).src,(J.edge w).dst,Or.inr ⟨H.label w,rfl,H.first w,H.last w,
        J.anchors (.inr w),J.anchors_mem w,(J.anchor_exists w).choose_spec.2.1,
        (J.anchor_exists w).choose_spec.2.2.2⟩⟩

end Arrangement

theorem Outline.cutting (H : Outline rim W) : rim.Cutting := by
  intro F hF hs hd
  let : Fintype ↥F := hF.fintype
  have hex (e : ↥F) : ∃ p q : ↥M, A.Wall e.val p q := by
    obtain ⟨x,v,hv,L,hp,hq,he⟩ := hs e.property
    exact ⟨⟨_,hp⟩,⟨_,hq⟩,x,v,hv,L,rfl,rfl,he⟩
  choose p q hw using hex
  let J : Arrangement H (↥F) :=
    ⟨Subtype.val,p,q,hw,fun i j h => hd i.property j.property (fun e => h (Subtype.ext e))⟩
  have he : ⋃₀ F = ⋃ e, J.S e := by
    ext x
    simp [J,Set.mem_sUnion,Set.mem_iUnion]
  rw [he]
  exact ⟨_,_,⟨J.cut⟩⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Arrangement.cut
#print axioms GilbertPollak.Plane.Outline.cutting
