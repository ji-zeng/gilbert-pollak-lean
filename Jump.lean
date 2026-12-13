import ArcBank
import RegionChain
import WallFamily

/-! Local data of a crossing number on the complement of an open chord. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
variable {D : Type} [MetricSpace D] (A : Atlas D)

structure Jump (S : Set D) (p q : D) where
  value : D → ℤ
  stable : ∀ x, A.inside x → x ∉ S → ∃ r > 0, ∀ z ∈ ball x r,
    A.inside z → z ∉ S → value z = value x
  left : A.NearSide S p q {z | A.inside z → value z = 1}
  right : A.NearSide S q p {z | A.inside z → value z = 0}

namespace Jump
variable {A} {S : Set D} {p q : D} (J : A.Jump S p q)

def Trace (F : Set D) (k : ℤ) : Prop :=
  ∀ z ∈ F, ∃ r > 0, ∀ x ∈ ball z r, A.inside x → J.value x = k

theorem same {T : Set D} (hc : IsPreconnected T)
    (hi : ∀ x ∈ T, A.inside x ∧ x ∉ S) {x y : D} (hx : x ∈ T) (hy : y ∈ T) :
    J.value x = J.value y := by
  apply eq_on_preconnected hc J.value _ hx hy
  intro z hz
  obtain ⟨r, hr, h⟩ := J.stable z (hi z hz).1 (hi z hz).2
  exact ⟨r, hr, fun w hw hw' => h w hw (hi w hw').1 (hi w hw').2⟩

theorem trace {a b : D} (wall : A.Wall S p q) (L : A.Arc a b)
    (hp : ∀ z ∈ L.side, z ≠ p) (hq : ∀ z ∈ L.side, z ≠ q) :
    ∃ k, J.Trace L.side k := by
  let T := fun _ : Unit => S
  have walls : ∀ i, A.Wall (T i) p q := fun _ => wall
  obtain ⟨B⟩ := A.arc_bank L (U := A.remainder T)
    (fun z hz => remainder_side (p := fun _ => p) (q := fun _ => q)
      walls (L.disjoint z hz) (fun _ => hp z hz) (fun _ => hq z hz))
  obtain ⟨x,hx⟩ := B.cell.nonempty
  have hi (y : D) (hy : y ∈ B.cell.pts) : A.inside y ∧ y ∉ S :=
    ⟨(B.cell.subset hy).1,fun h => (B.cell.subset hy).2 (mem_iUnion.mpr ⟨(),h⟩)⟩
  refine ⟨J.value x,?_⟩
  intro z hz
  obtain ⟨r,hr,h⟩ := B.collared z hz
  exact ⟨r,hr,fun w hw hiw => J.same B.cell.pre hi (h w hw hiw) hx⟩

end Jump
end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.Jump.trace
