import Regions
import Axes
import FiniteChords

/-! Local half-disks along a single marked chord. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

def Wall (S : Set D) (p q : D) : Prop :=
  ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo = p ∧ L.move L.hi = q ∧ S = L.move '' Ioo L.lo L.hi

def LeftAt (p q w : D) : Prop := 0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)

def NearSide (S : Set D) (p q : D) (V : Set D) : Prop :=
  ∀ z ∈ S, ∃ r > 0, ∀ w ∈ ball z r, A.LeftAt p q w → w ∈ V

/-- U is obtained by removing this chord and finitely many relatively
closed sets disjoint from it. -/
def Around (U S : Set D) : Prop :=
  IsOpen U ∧ U ⊆ {x | A.inside x} ∧ Disjoint U S ∧ S ⊆ interior (U ∪ S)

structure BanksOfWall (U S : Set D) (p q : D) where
  left : Region U
  right : Region U
  lp : p ∈ closure left.pts
  lq : q ∈ closure left.pts
  rp : p ∈ closure right.pts
  rq : q ∈ closure right.pts
  lside : A.NearSide S p q left.pts
  rside : A.NearSide S q p right.pts
  mid : ∃ o ∈ S, ∀ r : ℝ, 0 < r → ∃ w ∈ left.pts, ∃ z ∈ right.pts,
    dist w o < r ∧ dist z o < r ∧ A.dev w + A.dev z = 2 * A.dev o ∧ A.LeftAt p q w
  join : S ⊆ interior (closure left.pts ∪ closure right.pts)
  lc : S ⊆ closure left.pts
  rc : S ⊆ closure right.pts

theorem wall_inside {S : Set D} {p q : D} (h : A.Wall S p q) :
    S ⊆ {x | A.inside x} := by
  obtain ⟨x,v,hv,L,_,_,rfl⟩ := h
  rintro _ ⟨t,ht,rfl⟩
  exact L.interior _ ht.1 ht.2

end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.wall_inside
