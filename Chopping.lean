import Outline
import CutAlgebra
import RegionChain
import WallFamily
import ArcBank
import WallBanks
import RegionPaths

/-!
Derive the incidence and tree structure of a simultaneous cut from
individual chord separators. All faces below are actual components,
with no injectivity assumption on the development.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W E : Type} [Fintype W] [Fintype E] {M : Finset D} {rim : Rim B M}

structure Arrangement (H : Outline rim W) (E : Type) [Fintype E] where
  S : E → Set D
  p : E → ↥M
  q : E → ↥M
  wall : ∀ e, A.Wall (S e) (p e) (q e)
  dis : Pairwise fun i j => Disjoint (S i) (S j)

namespace Arrangement
variable {H : Outline rim W} (J : Arrangement H E)

def U := A.remainder J.S

theorem ho : IsOpen J.U := remainder_open J.wall

theorem hi : J.U ⊆ {x | A.inside x} := fun _ h => h.1

def bank (e : E) : A.BanksOfWall J.U (J.S e) (J.p e) (J.q e) :=
  Classical.choice (A.wall_banks (J.wall e) (remainder_around J.wall J.dis e))

def edge (w : W) : A.ArcBank (H.side w) J.U :=
  Classical.choice (A.arc_bank _ fun z hz =>
    remainder_side J.wall ((H.side w).disjoint z hz)
      (fun e he => H.unmarked w z hz (he.symm ▸ (J.p e).property))
      (fun e he => H.unmarked w z hz (he.symm ▸ (J.q e).property)))

def sep (e : E) : Separation A (J.S e) (J.p e) (J.q e) H.start H.stop H.mid :=
  Classical.choice (H.separate _ _ _ (J.wall e))

def point (C : Region J.U) : D := C.nonempty.choose

theorem pt (C : Region J.U) : J.point C ∈ C.pts := C.nonempty.choose_spec

def value (e : E) (C : Region J.U) : ℤ := (J.sep e).value (J.point C)

theorem off (e : E) {x : D} (h : x ∈ J.U) : x ∉ J.S e :=
  fun hx => h.2 (Set.mem_iUnion.mpr ⟨e,hx⟩)

theorem at_point (e : E) (C : Region J.U) {x : D} (hx : x ∈ C.pts) :
    J.value e C = (J.sep e).value x := by
  apply eq_on_preconnected C.pre _ _ (J.pt C) hx
  intro z hz
  obtain ⟨r, hr, h⟩ := (J.sep e).stable z (J.hi (C.subset hz)) (J.off e (C.subset hz))
  exact ⟨r,hr,fun w hw hw' => h w hw (J.hi (C.subset hw')) (J.off e (C.subset hw'))⟩

theorem one (e : E) :
    J.value e (J.bank e).left - J.value e (J.bank e).right = 1 := by
  obtain ⟨o,ho,h⟩ := (J.bank e).mid
  obtain ⟨r,hr,hr'⟩ := (J.sep e).crossing o ho
  obtain ⟨w,hw,z,hz,h₁,h₂,h₃,h₄⟩ := h r hr
  rw [J.at_point e _ hw,J.at_point e _ hz]
  exact hr' w z h₁ h₂ (J.hi ((J.bank e).left.subset hw))
    (J.hi ((J.bank e).right.subset hz)) h₃ h₄

theorem other (e d : E) (hne : d ≠ e) :
    J.value e (J.bank d).left = J.value e (J.bank d).right := by
  obtain ⟨o,ho,h⟩ := (J.bank d).mid
  obtain ⟨r,hr,hr'⟩ := (J.sep e).stable o (A.wall_inside (J.wall d) ho)
    (Set.disjoint_left.mp (J.dis hne) ho)
  obtain ⟨w,hw,z,hz,h₁,h₂,_⟩ := h r hr
  rw [J.at_point e _ hw,J.at_point e _ hz]
  have hw' := (J.bank d).left.subset hw
  have hz' := (J.bank d).right.subset hz
  exact (hr' w h₁ (J.hi hw') (J.off e hw')).trans (hr' z h₂ (J.hi hz') (J.off e hz')).symm

theorem boundary (e : E) (χ : ↥M → ℤ) :
    ∑ w, (χ (H.start w)-χ (H.stop w)) * J.value e (J.edge w).cell =
      χ (J.q e) - χ (J.p e) := by
  have hv (w : W) : J.value e (J.edge w).cell = (J.sep e).trace w := by
    obtain ⟨r,hr,h⟩ := (J.sep e).near w
    obtain ⟨x,hx,hx',_⟩ := (J.edge w).approach _ (H.onSide w) r hr
    exact (J.at_point e _ hx).trans (h x hx' (J.hi ((J.edge w).cell.subset hx)))
  simp_rw [hv]
  exact (J.sep e).balance χ

def system : CutSystem (Region J.U) (↥M) E W R.n where
  orig := rim.original
  src := J.p
  dst := J.q
  left := fun e => (J.bank e).left
  right := fun e => (J.bank e).right
  start := H.start
  stop := H.stop
  face := fun w => (J.edge w).cell
  gap := H.label
  bound := H.bounded
  total := H.total
  side := H.side_sum
  connected := by
    apply A.region_chain J.ho J.hi H.connected
    intro x hx hn
    have hu : x ∈ ⋃ e, J.S e := by
      by_contra h
      exact hn ⟨hx,h⟩
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hu
    exact ⟨e,(J.bank e).lc he,(J.bank e).rc he,(J.bank e).join he⟩
  sep := J.value
  one := J.one
  other := J.other
  boundary := J.boundary

theorem anchor_exists (w : W) :
    ∃ x ∈ (J.edge w).cell.pts, B.gap (H.label w) x ∧ (∀ j, B.gap j x → j = H.label w) ∧
      A.LeftAt (H.start w) (H.stop w) x := by
  obtain ⟨r,hr,h⟩ := H.only w
  obtain ⟨x,hx,hx',hl⟩ := (J.edge w).approach _ (H.onSide w) r hr
  obtain ⟨i,hi⟩ := B.cover x
  exact ⟨x,hx,(h x hx' i hi) ▸ hi,h x hx',hl⟩

end Arrangement
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Arrangement.system
#print axioms GilbertPollak.Plane.Arrangement.anchor_exists
