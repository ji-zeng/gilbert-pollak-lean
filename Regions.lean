import Atlas
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-! A region of an open set in a flat atlas. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- The path and connected components here are intrinsic. -/
def Region (U : Set D) := {S : Set D // ∃ x ∈ U, connectedComponentIn U x = S}

namespace Region
variable {U : Set D}
def pts (C : Region U) : Set D := C.val

def atPoint {x : D} (h : x ∈ U) : Region U := ⟨connectedComponentIn U x, x, h, rfl⟩

theorem mem {x : D} (h : x ∈ U) : x ∈ (atPoint h).pts := mem_connectedComponentIn h

theorem subset (C : Region U) : C.pts ⊆ U := by
  rcases C with ⟨_,x,h,rfl⟩
  exact connectedComponentIn_subset U x

theorem pre (C : Region U) : IsPreconnected C.pts := by
  rcases C with ⟨_,x,h,rfl⟩
  exact isPreconnected_connectedComponentIn

theorem nonempty (C : Region U) : C.pts.Nonempty := by
  rcases C with ⟨_,x,h,rfl⟩
  exact ⟨x,mem_connectedComponentIn h⟩

theorem eq_of_mem {x : D} {C : Region U} (h : x ∈ C.pts) (hx : x ∈ U) :
    atPoint hx = C := by
  rcases C with ⟨_,y,hy,rfl⟩
  exact Subtype.ext (connectedComponentIn_eq h).symm

end Region
end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.Region.eq_of_mem
