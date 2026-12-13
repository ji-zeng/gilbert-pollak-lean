import Realize
import Exposed
import SheetsTopology
import SheetsPatch
import SheetsPolar
import SheetsShell

/-!
A finite family of planar tiles with incidence data, before equipping
the assembly with a topology or metric. A point may occur more than
once in the plane. The incidence sets determine which copies are joined.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Classical Topology
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}

/-- The intersection of two caps inside the disk is an edge segment.
Its endpoints can be absent, for instance if a leaf is an endpoint. -/
def Sheets.Interval (B : Sheets D) {I : D → Prop} (U : Set {x | I x}) : Prop :=
  (∃ T ∈ B.tiles, ∀ x ∈ U, x.val ∈ T) ∧ U.Nonempty ∧
    Convex ℝ ((fun x : {x | I x} => B.p x) '' U)

structure Development (R : Reciprocal a b P l) (D : Type) where
  B : Sheets D
  inside : D → Prop
  charts : ∀ x, inside x → ∃ C : B.Window x Set.univ,
    ∀ z ∈ Metric.ball (0 : ℂ) C.r, inside (C.lift z)
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i x, gap i x → ∃ T ∈ B.tiles, x ∈ T ∧ ∀ z ∈ T, gap i z
  tile : ∀ T ∈ B.tiles, ∃ i, ∀ x ∈ T, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ B.p x = c + t • ray c d) ∧
      (inside x → B.Supported x {y |
        (gap i y → wedge (ray c d) (B.p y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (B.p y - c))})
  M : Finset D
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, B.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, B.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, B.Edge (start w) (stop w)
  out : ∀ w z, z ∈ (side w).pts → ¬ inside z
  collar : ∀ w z, z ∈ (side w).pts →
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : B.Window z {v | 0 ≤ N v}),
      ∀ v ∈ halfDisk N C.r, (inside (C.lift v) ↔ 0 < N v) ∧
        (0 < N v → 0 < wedge (B.p (stop w) - B.p (start w)) (B.p (C.lift v) - B.p (start w)))
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  polar : ∀ m : ↥M, B.FanChart inside m (side (start.symm m)).pts (side (stop.symm m)).pts
  stack : ∀ i ≤ R.n, B.Stack inside {x | gap i x.val}
  shared : ∀ i j, R.E i j → B.Interval (I := inside) {x | gap i x.val ∧ gap j x.val}
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    ∃ x, inside x ∧ gap k x ∧ gap i x ∧ gap j x

namespace Development
variable {R : Reciprocal a b P l} (H : Development R D)
section
variable [t : TopologicalSpace D] (h : H.B.Induced t)
include h

theorem closed_gap (i : ℕ) : IsClosed {z | H.gap i z} := by
  let _ := h.1
  let F := {T ∈ H.B.tiles | ∀ z ∈ T, H.gap i z}
  have fin : F.Finite := H.B.fin.subset fun _ ht => ht.1
  have he : {z | H.gap i z} = ⋃₀ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨T,ht,hx',hg⟩ := H.closed i x hx
      exact ⟨T,⟨ht,hg⟩,hx'⟩
    · rintro ⟨T,ht,hx⟩
      exact ht.2 x hx
  rw [he]
  exact (fin.isCompact_sUnion fun T ht => h.2.2.1 T ht.1).isClosed

theorem interior_charts : PlaneCharts H.B.p H.inside := by
  intro x hx
  obtain ⟨C,hC⟩ := H.charts x hx
  obtain ⟨U,hr,he⟩ := C.patch h
  exact ⟨U,by rw [hr,he]; exact hC⟩

theorem side_charts (w : ↥H.M) (z : D) (hz : z ∈ (H.side w).pts) :
    HalfCharts H.B.p H.inside (H.start w) (H.stop w) z := by
  obtain ⟨N,hn,C,hC⟩ := H.collar w z hz
  obtain ⟨U,hr,he⟩ := C.patch h
  exact ⟨N,hn,U,by rw [hr,he]; exact hC⟩

end
variable [t : TopologicalSpace D]

def model (h : H.B.Induced t) : TopModel R D where
  p := H.B.p
  continuous := h.2.1
  inside := H.inside
  charts := H.interior_charts h
  gap := H.gap
  finite := H.finite
  closed := H.closed_gap h
  tiles := H.B.tiles
  fin := H.B.fin
  cover := H.B.cover
  tile := fun T ht => ⟨h.2.2.1 T ht,H.B.injective T ht,H.B.convex T ht,H.tile T ht⟩
  meet := H.meet
  contact := by
    intro i j x he hi hj
    obtain ⟨c,d,F,Q,r,L,ht,hn⟩ := H.contact i j x he hi hj
    exact ⟨c,d,F,Q,r,L,ht,fun hx => (h.2.2.2 _ _).mpr (hn hx)⟩
  M := H.M
  boundary := H.boundary
  terminal := H.terminal
  original := H.original
  sites := H.sites
  start := H.start
  stop := H.stop
  side := fun w => ⟨(H.side w).pts,(H.side w).connected h,(H.side w).ends h,H.out w,
    H.side_charts h w⟩
  unmarked := H.unmarked
  outer := H.outer
  label := H.label
  unique := H.unique
  walk := H.walk
  polar := fun m => Classical.choice ((H.polar m).polar h)

theorem joined (h : H.B.Induced t) : (H.model h).Joined := by
  constructor
  · intro i hi
    exact (H.stack i hi).shell h
  · intro i j e
    obtain ⟨sub,ne,cv⟩ := H.shared i j e
    exact Sheets.connected_part (I := H.inside) h sub ne cv
  · intro i k j a b c
    obtain ⟨x,hx,hk,hi,hj⟩ := H.fork i k j a b c
    exact ⟨⟨x,hx⟩,hk,hi,hj⟩

omit [TopologicalSpace D] in
include H in
theorem realize : HasJoinedModel R := by
  obtain ⟨τ,h⟩ := H.B.induce
  exact ⟨D,τ,h.1,H.model h,H.joined h⟩

end Development
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Development.closed_gap
#print axioms GilbertPollak.Plane.Development.model
#print axioms GilbertPollak.Plane.Development.joined
#print axioms GilbertPollak.Plane.Development.realize
