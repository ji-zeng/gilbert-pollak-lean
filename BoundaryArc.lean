import Wall
import Ends

/-! Side collars in the intrinsic metric. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- An open boundary interval, directed with the interior on its left.
The endpoints themselves can be reflex marks. -/
structure Arc (p q : D) where
  side : Set D
  connected : IsConnected side
  ends : p ∈ closure side ∧ q ∈ closure side
  disjoint : ∀ z ∈ side, ¬ A.inside z
  collar : ∀ z ∈ side, ∃ r > 0, (∃ C : A.SideChart z, C.r = r) ∧
    ∀ x ∈ ball z r, A.inside x → A.LeftAt p q x

/-- A component adjacent to an open side. -/
structure ArcBank {p q : D} (s : A.Arc p q) (U : Set D) where
  cell : Region U
  src : p ∈ closure cell.pts
  dst : q ∈ closure cell.pts
  collared : ∀ z ∈ s.side, ∃ r > 0, ∀ x ∈ ball z r, A.inside x → x ∈ cell.pts
  approach : ∀ z ∈ s.side, ∀ r > 0, ∃ x ∈ cell.pts, dist x z < r ∧ A.LeftAt p q x

theorem ArcBank.near {p q : D} {s : A.Arc p q} {U : Set D} (B : A.ArcBank s U)
    {z : D} (hz : z ∈ s.side) : z ∈ closure B.cell.pts := by
  refine Metric.mem_closure_iff.mpr ?_
  intro r hr
  obtain ⟨x,hx,hd,_⟩ := B.approach z hz r hr
  exact ⟨x,hx,by rwa [dist_comm]⟩

end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.ArcBank.near
