import TraceSum
import LiftJump
import Dissect
import SideData
import Radial

/-!
Physical boundary data with no cutting assumptions. A small link at a
corner runs from the outgoing to the incoming side. Both maps from sides
to endpoints are bijections on marks, even when the development repeats.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Finset Metric
open scoped Classical Topology
variable {W : Type} [Fintype W] {D : Type} [MetricSpace D] {A : Atlas D}
  {a b : ℂ} {P : Finset ℂ} {l : ℝ} {R : Reciprocal a b P l}
  {M : Finset D} {B : Banks R A} {rim : Rim B M}

/-- The interior charts already provide local path connectivity. -/
theorem Atlas.locally_paths (A : Atlas D) : LocallyPathConnectedSpace {x | A.inside x} := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro T hT
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hT
  let C := (A.devChart x x.property).some
  let r := min d C.r
  have hr : 0 < r ∧ r ≤ C.r := ⟨lt_min hd C.pos,min_le_right _ _⟩
  refine ⟨ball x r,ball_mem_nhds x hr.1,?_,(ball_subset_ball (min_le_left _ _)).trans h⟩
  ·
    have hu : ball x.val r ⊆ ball x.val C.r := ball_subset_ball hr.2
    have sub : ball (A.dev x) r ⊆ ball (A.dev x) C.r := ball_subset_ball hr.2
    have him : ball x.val r = C.lift '' (ball (A.dev x) r) := by
      ext z
      constructor
      · intro hz
        exact ⟨A.dev z, by rw [mem_ball, C.iso _ (hu hz) _ (mem_ball_self C.pos)]; exact hz,
          C.lift_dev (hu hz)⟩
      rintro ⟨y,hy,rfl⟩
      rw [mem_ball,← C.iso _ (C.lift_mem _ (sub hy)) _ (mem_ball_self C.pos), C.dev_lift _ (sub hy)]
      exact hy
    have hp : IsPathConnected (ball x.val r) := by
      rw [him]
      exact ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr.1⟩).image'
        (C.continuous.mono sub)
    exact hp.preimage_coe fun z hz => C.inside _ (hu hz)


structure Perimeter (rim : Rim B M) (W : Type) [Fintype W] where
  start : W ≃ ↥M
  stop : W ≃ ↥M
  side : ∀ w, A.Arc (start w) (stop w)
  unmarked : ∀ w z, z ∈ (side w).side → z ∉ M
  cover : ∀ z, ¬ A.inside z → z ∉ M → ∃ w, z ∈ (side w).side
  label : W → ℕ
  unique : ∀ w z, z ∈ (side w).side → ∀ i, B.gap i z → i = label w
  walk : ∀ i ≤ R.n, Walk start stop (rim.original i) (rim.original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  corners : ∀ m : ↥M, A.Corner m (side (start.symm m)).side (side (stop.symm m)).side

namespace Perimeter
variable (H : Perimeter rim W)

theorem gap (w : W) {z : D} (hz : z ∈ (H.side w).side) : B.gap (H.label w) z := by
  obtain ⟨i,hi⟩ := B.cover z
  exact (H.unique w z hz i hi) ▸ hi

theorem ends (w : W) : B.gap (H.label w) (H.start w) ∧ B.gap (H.label w) (H.stop w) := by
  have sub : closure (H.side w).side ⊆ {z | B.gap (H.label w) z} :=
    closure_minimal (fun _ hz => H.gap w hz) (B.closed _)
  exact ⟨sub (H.side w).ends.1,sub (H.side w).ends.2⟩

include H in
theorem sides : A.StraightSides B.old M := by
  apply B.side_data_of_unique rim
  intro z hz h
  obtain ⟨w,hw⟩ := H.cover z hz h
  obtain ⟨_,_,⟨C,_⟩,_⟩ := (H.side w).collar z hw
  exact ⟨⟨C⟩,H.label w,H.gap w hw,H.unique w z hw⟩

def ofLift (H : Perimeter rim W) (hc : IsPreconnected {x | A.inside x})
    (hl : CircleLift {x | A.inside x}) :
    Outline rim W where
  connected := hc
  existsSide := ⟨H.start.symm (rim.original 0)⟩
  start := H.start
  stop := H.stop
  side := H.side
  mid := fun w => (H.side w).connected.nonempty.choose
  onSide := fun w => (H.side w).connected.nonempty.choose_spec
  unmarked := H.unmarked
  label := H.label
  bounded := fun w => B.finite _ _ (H.ends w).1
  first := fun w => (H.ends w).1
  last := fun w => (H.ends w).2
  only := by
    intro w
    obtain ⟨r, hr, h⟩ := B.local_gap (H.unique w _ (H.side w).connected.nonempty.choose_spec)
    exact ⟨r,hr,fun x hx => (h x hx).2⟩
  walk := H.walk
  separate := by
    intro S p q wall
    obtain ⟨J⟩ := A.jump_of_lift hl wall
    exact separation_of_jump wall J _ _ H.side _
      (fun w => (H.side w).connected.nonempty.choose_spec) H.unmarked rim.onBoundary H.corners

def outline (H : Perimeter rim W) [SimplyConnectedSpace {x | A.inside x}] :
    Outline rim W := by
  let _ := A.locally_paths
  exact H.ofLift (isPreconnected_iff_preconnectedSpace.mpr inferInstance) circle_lift

include H in
theorem cutting [SimplyConnectedSpace {x | A.inside x}] : rim.Cutting :=
  H.outline.cutting

end Perimeter
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Atlas.locally_paths
#print axioms GilbertPollak.Plane.Perimeter.sides
#print axioms GilbertPollak.Plane.Perimeter.cutting
