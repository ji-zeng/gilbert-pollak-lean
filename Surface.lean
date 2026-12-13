import Bridge
import Perimeter
import Tiles

/-!
Physical surface data for a finite polygonal construction.
All cutting properties, all analytic facts about the envelope, and the
line-sector condition are consequences of these data.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D}

structure Surface (R : Reciprocal a b P l) (A : Atlas D) where
  banks : Banks R A
  tiles : banks.Tiled
  marks : Finset D
  rim : Rim banks marks
  perimeter : Perimeter rim (↥marks)
  corners : ∀ z ∈ marks, A.SectorCover z
  simple : SimplyConnectedSpace {x | A.inside x}

namespace Surface
variable (H : Surface R A)

def cap (H : Surface R A) : Capped R A := by
  let _ := H.simple
  have side := H.perimeter.sides
  have radial := (side.radial_sectors H.corners).1
  exact ⟨H.banks,H.marks,H.rim,H.tiles.sectors,radial,H.tiles.finiteSectors _,
    side,H.perimeter.cutting⟩

include H in
theorem hasCap : HasCap R :=
  ⟨D,_,H.tiles.compactSpace,A,⟨H.cap⟩⟩

include H in
theorem bound : Real.sqrt 3 / 2 * mst (insert a P) ≤ l :=
  bound_of_cap R H.hasCap

end Surface

def HasSurface (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : MetricSpace D) (A : Atlas D), Nonempty (Surface R A)

theorem HasSurface.hasCap (h : HasSurface R) : HasCap R := by
  obtain ⟨_,_,_,⟨H⟩⟩ := h
  exact H.hasCap

def SurfaceLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l),
    a ∉ P → 3 < (insert a P).card → R.EmbeddedTree → HasSurface R

theorem gilbert_pollak_of_surfaces (h : SurfaceLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_embedded (fun a b P l R ha ht he => (h a b P l R ha ht he).hasCap)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Surface.cap
#print axioms GilbertPollak.Plane.Surface.bound
#print axioms GilbertPollak.Plane.gilbert_pollak_of_surfaces
