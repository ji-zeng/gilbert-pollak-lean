import Assembly
import Direction
import Banks
import Normal
import MaxLine
import Crease

/-!
Interface for cutting a physical disk by finitely many disjoint open
segments. The face data have no angles, forces, convex functions or
numerical inequalities about graph costs. The orientation convention is
that every boundary side has the disk on its left.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {V I : Type} {M : Finset D}

def Banks.Sectors (B : Banks R A) : Prop :=
  ∀ x, A.inside x → ∀ v, ‖v‖ = 1 → ∀ L : A.Line x v,
    LocalSectors (fun i t => B.gap i (L.move t)) L.lo L.hi

def Banks.lines [CompactSpace D] (B : Banks R A) (sectors : B.Sectors)
    {u : D → ℝ} (h : A.Greatest B.old u) (d : Direction R) :
    PhysicalLines D R.E d.index :=
  let f : Flow A d.d := ⟨d.unit,fun x hx => Classical.choice (A.line_exists x hx _ d.unit)⟩
  { toChords := f.chords
    gap := B.gap
    bound := R.n + 1
    finite := fun i z h => Nat.lt_succ_of_le (B.finite i z h)
    closed := B.closed
    meet := B.meet
    jump := d.jump
    old := B.old
    raised := u
    affine := by
      intro i
      obtain ⟨c,hc⟩ := B.old_affine i
      refine ⟨form R.u (R.X i) (R.Y i) (Complex.I * d.d), c, ?_⟩
      intro z hz
      rw [hc z hz,form_split d.unit,d.slope,d.intSlope]
      rfl
    local_old := f.convex B.old_convex
    local_raised := f.convex h.1
    grow := fun x _ => h.2.2 _ B.old_convex (fun _ _ => rfl) x
    fixed := h.2.1
    sectors := by
      intro x hx
      change A.inside x at hx
      simpa only [Flow.chords, hx, dite_true] using sectors x hx d.d d.unit (f.lines x hx) }

/-- Marked positions and gap order on the completed boundary. -/
structure Rim (B : Banks R A) (M : Finset D) where
  onBoundary : ∀ i ∈ M, ¬ A.inside i
  terminal : ∀ i ∈ M, A.dev i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, A.dev (original i) = R.p i

variable {rim : Rim B M}

/-- An open face for each interior dual vertex. Exterior leaves have
empty faces, and anchors just inside the corresponding side. -/
structure Cut (rim : Rim B M) (S : Set D) (V I : Type*) where
  G : Network V (↥M) I R.n
  marks : G.original = rim.original
  length : ∀ e ∈ G.edges, G.length e = dist (A.dev (G.source e)) (A.dev (G.target e))
  inc : G.Incidence
  tree : G.RootedDual
  cell : V → Set D
  op : ∀ f, IsOpen (cell f)
  connected : ∀ f, IsPreconnected (cell f)
  inward : ∀ f z, z ∈ cell f → A.inside z
  avoids : ∀ f z, z ∈ cell f → z ∉ S
  anchor : V → D
  inside : ∀ f, A.inside (anchor f)
  inner : ∀ f, (¬ ∃ j, G.exterior f j) → anchor f ∈ cell f
  outer : ∀ f i, G.exterior f i → B.gap i (anchor f) ∧ cell f = ∅ ∧
    ∀ j, B.gap j (anchor f) → j = i
  path : ∀ f g, G.adjacent f g → ∃ c : ℝ → D, Continuous c ∧ c 0 = anchor f ∧ c 1 = anchor g ∧
    ∀ t, A.inside (c t) ∧ c t ∈ interior (closure (cell f) ∪ closure (cell g))

  edges : ∀ e ∈ G.edges,
    let p : D := G.source e
    let q : D := G.target e
    let f := G.left e
    let g := G.right e
    p ∈ closure (cell f) ∧ q ∈ closure (cell f) ∧
    ((p ∈ closure (cell g) ∧ q ∈ closure (cell g) ∧
      ∃ o ∈ closure (cell g), A.inside o ∧
        ∀ r : ℝ, 0 < r → ∃ w ∈ cell f, ∃ z ∈ cell g,
          dist w o < r ∧ dist z o < r ∧ A.dev w + A.dev z = 2 * A.dev o ∧
          0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)) ∨
     (∃ i, G.exterior g i ∧ B.gap i p ∧ B.gap i q ∧
        ∃ w ∈ cell f, B.gap i w ∧ 0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)))

namespace Cut
variable {S : Set D} (J : Cut rim S V I)

def realization : Realization J.G (insert a P) where
  p := fun z => A.dev z
  mem := fun z => rim.terminal _ z.property
  covers := by
    intro x hx
    rw [← R.covers] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨i,le, by rw [J.marks]; exact rim.sites i le⟩
  length := J.length

/-- Coordinate choices, made only after the cut has been constructed. -/
structure Planes (u : D → ℝ) where
  x : V → ℝ
  y : V → ℝ
  c : V → ℝ
  formula : ∀ f z, z ∈ closure (J.cell f) →
    u z = form R.u (x f) (y f) (A.dev z) + c f
  outside : ∀ f j, J.G.exterior f j → x f = (R.X j : ℝ) ∧ y f = (R.Y j : ℝ) ∧
    ∀ z, B.gap j z → B.old z = form R.u (x f) (y f) (A.dev z) + c f

variable {J} {u : D → ℝ} (L : J.Planes u)

theorem Planes.jump (h : A.Greatest B.old u) (e : I) (he : e ∈ J.G.edges) :
    ∃ k : ℝ, 0 ≤ k ∧ vec R.u (L.x (J.G.left e)) (L.y (J.G.left e)) -
      vec R.u (L.x (J.G.right e)) (L.y (J.G.right e)) =
      (k : ℂ) * (J.realization.p (J.G.source e) - J.realization.p (J.G.target e)) := by
  let f := J.G.left e
  let g := J.G.right e
  let p : D := J.G.source e
  let q : D := J.G.target e
  obtain ⟨hp,hq,H⟩ := J.edges e he
  have ep := (L.formula f p hp).symm
  have eq := (L.formula f q hq).symm
  rcases H with ⟨hp',hq',o,ho,hi,near⟩ | ⟨i,hi,hpi,hqi,w,hw,hwi,hw'⟩
  · apply normal_jump (ep.trans (L.formula g p hp')) (eq.trans (L.formula g q hq'))
    apply interior_test h.1 o hi (L.formula g o ho)
    intro r hr
    obtain ⟨w,hw,z,hz,h₁,h₂,h₃,h₄⟩ := near r hr
    exact ⟨w,z,h₁,h₂,h₃,h₄,L.formula f w (subset_closure hw),L.formula g z (subset_closure hz)⟩
  · obtain ⟨_,_,old⟩ := L.outside g i hi
    have bp := h.2.1 p (rim.onBoundary p (J.G.source e).property)
    have bq := h.2.1 q (rim.onBoundary q (J.G.target e).property)
    apply normal_jump (ep.trans (bp.trans (old p hpi))) (eq.trans (bq.trans (old q hqi)))
    refine ⟨A.dev w, hw', ?_⟩
    rw [← old w hwi, ← L.formula f w (subset_closure hw)]
    exact h.2.2 _ B.old_convex (fun _ _ => rfl) w

def Planes.dissection (h : A.Greatest B.old u) :
    Dissection (insert a P) R.u R.p R.n R.X R.Y V (↥M) I where
  G := J.G
  realize := J.realization
  sites := by
    intro i hi
    rw [J.marks]
    exact rim.sites i hi
  tree := J.tree
  inc := J.inc
  x := L.x
  y := L.y
  outer := fun f j h => ⟨(L.outside f j h).1,(L.outside f j h).2.1⟩
  jump := L.jump h

def Planes.paths [CompactSpace D] (h : A.Greatest B.old u) (hs : B.Sectors) (d : Direction R) :
    PhysicalPaths (B.lines hs h d) J.G.adjacent J.G.exterior
      (fun f => d.select (L.x f) (L.y f)) where
  face := fun f => closure (J.cell f)
  closed := fun _ => isClosed_closure
  affine := by
    intro f
    refine ⟨form R.u (L.x f) (L.y f) (Complex.I*d.d), L.c f, ?_⟩
    intro z hz
    change u z = _
    rw [L.formula f z hz,form_split d.unit,d.slope]
    rfl
  anchor := J.anchor
  inside := J.inside
  inner := fun f hf => interior_maximal subset_closure (J.op f) (J.inner f hf)
  outer := by
    intro f i hi
    refine ⟨?_,(J.outer f i hi).2.2⟩
    rw [(L.outside f i hi).1,(L.outside f i hi).2.1,d.intSlope]
  path := J.path

theorem Planes.data [CompactSpace D] (L : J.Planes u) (h : A.Greatest B.old u)
    (hs : B.Sectors) : HasPhysicalData (insert a P) R :=
  ⟨V,↥M,I,D,_,L.dissection h,B.lines hs h R.firstAxis,B.lines hs h R.secondAxis,
   ⟨L.paths h hs R.firstAxis⟩,⟨L.paths h hs R.secondAxis⟩⟩

end Cut
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Cut.Planes.jump
#print axioms GilbertPollak.Plane.Cut.Planes.data
