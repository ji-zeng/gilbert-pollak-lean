import Mathlib.Analysis.Convex.Topology
import Development
import Identification

/-! Reduction to geometry on a prescribed pasting. See Inequality.lean for the proof. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Gap
variable {s t : ℂ}

/-- All data for one gap before the tile identifications. The occurrence
indices run from 0 to inner.length + outside.length. They are distinct
even for physically coincident copies of the same leaf. -/
structure Plan (S : Set ℂ) (P : Finset ℂ) (s t : ℂ) where
  C : Recipe S P s t
  T : Triangulation P s C.first C.inner t C.outside
  fans : BankFans s C.first C.inner T.incident
  pos : ℕ → ℂ
  slots : Register pos 0 (C.inner.length + C.outside.length) s C.first C.inner C.outside
 

theorem Plan.exists_of_recipe (C : Recipe S P s t) : Nonempty (Plan S P s t) := by
  obtain ⟨T,ht⟩ := C.fill.fans C.trail
  obtain ⟨p,hp⟩ := register_exists C.trail C.stop
  exact ⟨⟨C,T,ht,p,hp⟩⟩

namespace Plan
variable (G : Plan S P s t)

def last := G.C.inner.length + G.C.outside.length

def faces := G.T.labels 0 G.last

theorem ears : Ears G.pos 0 G.last G.faces := G.T.indexed G.slots

theorem number : G.faces.length + 1 = G.last ∧ 2 ≤ G.last := by
  simpa only [zero_add,last] using G.ears.length

theorem triangles : ∀ q ∈ G.faces, 0 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ G.last ∧
    0 < area (G.pos q.1) (G.pos q.2.1) (G.pos q.2.2) := G.ears.faces

theorem incidence : (darts G.faces).Nodup ∧ ∀ x y,
    (x,y) ∈ darts G.faces ∧ (y,x) ∉ darts G.faces ↔ Border 0 G.last x y :=
  ⟨G.ears.unique,G.ears.perimeter⟩

theorem bank_fan {u v w : ℂ} {M : List ℂ} (n : ℕ) (hn : n < G.C.inner.length)
    (slot : (s::G.C.first::G.C.inner).drop n = u::v::w::M) :
    Fan u v w (star G.pos n G.faces) := by
  have he := G.T.star_eq G.slots n hn
  rw [zero_add] at he
  rw [show star G.pos n G.faces = G.T.incident n from he]
  exact G.fans.at_slot n slot

end Plan
end Gap

/-- All bank plans for the very same embedded tree. -/
def Planned (R : Reciprocal a b P l) (S : Set ℂ) : Prop :=
  ∀ i ≤ R.n, Nonempty (Gap.Plan S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i))

theorem Reciprocal.planned (R : Reciprocal a b P l)
    (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) : Planned R S := by
  intro i hi
  obtain ⟨C⟩ := R.recipes T many i hi
  exact Gap.Plan.exists_of_recipe C

def Developed (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type), Nonempty (Development R D)

theorem Developed.hasCap (h : Developed R) : HasCap R := by
  obtain ⟨_,⟨H⟩⟩ := h
  exact H.realize.model.hasCap

/-- Assembly condition, proved in Inequality.lean. Supply the planar
incidences and the local sector data for the assembled drawing. The
topology, metric, extension and rounding are conclusions downstream. -/
def AssemblyLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Planned R S → Developed R

theorem gilbert_pollak_of_assembly (assemble : AssemblyLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T := by
  apply gilbert_pollak_of_embedded
  rintro a b P l R ha hm ⟨S,tree⟩
  exact (assemble a b P l R S ha hm tree (R.planned tree hm)).hasCap

/-- The same reduction with no assumptions about assembly. -/
theorem assembly_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Planned R S ∧ ¬ Developed R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,⟨S,tree⟩,absent⟩ := embedded_obstruction h
  exact ⟨T,a,b,R,S,prime,ha,hm,fail,tree,R.planned tree (by rwa [insert_erase ha]),
    fun model => absent model.hasCap⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Gap.Plan.incidence
#print axioms GilbertPollak.Plane.Gap.Plan.bank_fan
#print axioms GilbertPollak.Plane.Reciprocal.planned
#print axioms GilbertPollak.Plane.gilbert_pollak_of_assembly
#print axioms GilbertPollak.Plane.assembly_obstruction


/-! A concrete candidate for the surface, before verifying its local
properties. The only inter-gap pairings are reversed *bank* darts.
Interior diagonals and exposed sides carry independent occurrence
indices, even if their planar endpoints happen to agree. -/
namespace GilbertPollak.Plane
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

def Plans (R : Reciprocal a b P l) (S : Set ℂ) :=
  (i : Fin (R.n + 1)) → Gap.Plan S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i)

def Planned.choose (h : Planned R S) : Plans R S :=
  fun i => Classical.choice (h i (Nat.le_of_lt_succ i.isLt))

namespace Plans
variable (G : Plans R S)

abbrev Index := (i : Fin (R.n + 1)) × Fin ((G i).faces.length)

def face (x : G.Index) : Gap.Face := (G x.1).faces.get x.2

def slot (x : G.Index) (d : Fin 3) : ℕ :=
  if d = 0 then (G.face x).1 else if d = 1 then (G.face x).2.1 else (G.face x).2.2

def site (x : G.Index) (d : Fin 3) := (G x.1).pos (G.slot x d)

def bank (x : G.Index) (d : Fin 3) : Prop :=
  (G.slot x d = (G x.1).last ∧ G.slot x (d+1) = 0) ∨
  (G.slot x d < (G x.1).C.inner.length ∧ G.slot x (d+1) = G.slot x d + 1)

def Match (x y : G.Index) (d e : Fin 3) : Prop :=
  G.site x d = G.site y (e+1) ∧ G.site x (d+1) = G.site y e ∧
   ((x.1 = y.1 ∧ G.slot x d = G.slot y (e+1) ∧ G.slot x (d+1) = G.slot y e) ∨
    (x.1 ≠ y.1 ∧ G.bank x d ∧ G.bank y e))

theorem reverse {x y : G.Index} {d e : Fin 3} (h : G.Match x y d e) :
    G.Match y x e d := by
  refine ⟨h.2.1.symm,h.1.symm,?_⟩
  rcases h.2.2 with ⟨g,i,j⟩|⟨g,i,j⟩
  · exact .inl ⟨g.symm,j.symm,i.symm⟩
  · exact .inr ⟨Ne.symm g,j,i⟩

def triangle (x : G.Index) : Set ℂ := convexHull ℝ (range (G.site x))

def common (x y : G.Index) : Set ℂ :=
  ⋃ q : {q : Fin 3 × Fin 3 // G.Match x y q.1 q.2},
      segment ℝ (G.site x q.val.1) (G.site x (q.val.1 + 1))

theorem mem_common {x y : G.Index} {z : ℂ} :
    z ∈ G.common x y ↔ ∃ d e, G.Match x y d e ∧
      z ∈ segment ℝ (G.site x d) (G.site x (d+1)) := by
  constructor
  · intro h
    obtain ⟨⟨⟨d,e⟩,hp⟩,hz⟩ := mem_iUnion.mp h
    exact ⟨d,e,hp,hz⟩
  · rintro ⟨d,e,hp,hz⟩
    exact mem_iUnion.mpr ⟨⟨(d,e),hp⟩,hz⟩

theorem side_sub (x : G.Index) (d : Fin 3) :
    segment ℝ (G.site x d) (G.site x (d+1)) ⊆ G.triangle x :=
  (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (mem_range_self d)) (subset_convexHull ℝ _ (mem_range_self (d+1)))

def pasting : Pasting G.Index where
  tile := G.triangle
  compact x := (finite_range (G.site x)).isCompact_convexHull ℝ
  convex x := convex_convexHull ℝ _
  pair := G.common
  symm x y z h := by
    obtain ⟨d,e,hp,hz⟩ := G.mem_common.mp h
    refine G.mem_common.mpr ⟨e,d,G.reverse hp,?_⟩
    rwa [hp.1,hp.2.1,segment_symm] at hz
  sub x y := by
    intro z h
    obtain ⟨d,_,_,hz⟩ := G.mem_common.mp h
    exact G.side_sub x d hz
  closed x y := by
    apply isClosed_iUnion_of_finite
    intro q
    rw [← convexHull_pair]
    exact (Set.finite_singleton _ |>.insert _).isClosed_convexHull ℝ

def seams := G.pasting.glue

abbrev Point := G.seams.Point

def sheets : Sheets G.Point := G.seams.sheets

def gap (i : ℕ) (u : G.Point) : Prop := ∃ x : G.Index, x.1.val = i ∧ u ∈ G.seams.part x

theorem gap_finite (i : ℕ) (u : G.Point) (h : G.gap i u) : i ≤ R.n := by
  obtain ⟨x,rfl,_⟩ := h
  exact Nat.le_of_lt_succ x.1.isLt

theorem gap_closed (i : ℕ) (u : G.Point) (h : G.gap i u) :
    ∃ T ∈ G.sheets.tiles, u ∈ T ∧ ∀ z ∈ T, G.gap i z := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨G.seams.part x,mem_range_self x,hx,fun _ hz => ⟨x,rfl,hz⟩⟩

theorem tile_gap : ∀ T ∈ G.sheets.tiles, ∃ i, ∀ z ∈ T, G.gap i z := by
  rintro _ ⟨x,rfl⟩
  exact ⟨x.1.val,fun _ hz => ⟨x,rfl,hz⟩⟩

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.pasting
#print axioms GilbertPollak.Plane.Plans.sheets
#print axioms GilbertPollak.Plane.Plans.gap_closed


namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Classical Topology
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Plans
variable (G : Plans R S)

theorem positive (x : G.Index) :
    0 < Gap.area (G.site x 0) (G.site x 1) (G.site x 2) := by
  have hh := (G x.1).triangles (G.face x) (List.get_mem _ x.2)
  exact hh.2.2.2.2

theorem glued {x y : G.Index} {d e : Fin 3} (h : G.Match x y d e) :
    segment ℝ (G.site x d) (G.site x (d+1)) ⊆
      G.seams.pos '' (G.seams.part x ∩ G.seams.part y) := by
  rw [G.seams.intersection]
  intro z hz
  exact G.pasting.glued_pair (G.mem_common.mpr ⟨d,e,h,hz⟩)

/-- The geometric data, specialized to the constructed point set,
its computed family of tiles, and its prescribed gap labels. -/
structure Geometry where
  inside : G.Point → Prop
  charts : ∀ x, inside x → ∃ C : G.sheets.Window x Set.univ,
    ∀ z ∈ Metric.ball (0 : ℂ) C.r, inside (C.lift z)
  meet : ∀ i j x, G.gap i x → G.gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → G.gap i x → G.gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ G.sheets.p x = c + t • ray c d) ∧
      (inside x → G.sheets.Supported x {y |
        (G.gap i y → wedge (ray c d) (G.sheets.p y - c) ≤ 0) ∧
        (G.gap j y → 0 ≤ wedge (ray c d) (G.sheets.p y - c))})
  M : Finset G.Point
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, G.sheets.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, G.sheets.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, G.sheets.Edge (start w) (stop w)
  out : ∀ w z, z ∈ (side w).pts → ¬ inside z
  collar : ∀ w z, z ∈ (side w).pts →
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : G.sheets.Window z {v | 0 ≤ N v}),
      ∀ v ∈ halfDisk N C.r, (inside (C.lift v) ↔ 0 < N v) ∧
        (0 < N v → 0 < wedge (G.sheets.p (stop w) - G.sheets.p (start w)) (G.sheets.p (C.lift v) - G.sheets.p (start w)))
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, G.gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  polar : ∀ m : ↥M, G.sheets.FanChart inside m (side (start.symm m)).pts (side (stop.symm m)).pts
  stack : ∀ i ≤ R.n, G.sheets.Stack inside {x | G.gap i x.val}
  shared : ∀ i j, R.E i j → G.sheets.Interval (I := inside) {x | G.gap i x.val ∧ G.gap j x.val}
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    ∃ x, inside x ∧ G.gap k x ∧ G.gap i x ∧ G.gap j x

variable {G}

def Geometry.development (H : G.Geometry) : Development R G.Point where
  B := G.sheets
  gap := G.gap
  finite := G.gap_finite
  closed := G.gap_closed
  tile := G.tile_gap
  inside := H.inside
  charts := H.charts
  meet := H.meet
  contact := H.contact
  M := H.M
  boundary := H.boundary
  terminal := H.terminal
  original := H.original
  sites := H.sites
  start := H.start
  stop := H.stop
  side := H.side
  out := H.out
  collar := H.collar
  unmarked := H.unmarked
  outer := H.outer
  label := H.label
  unique := H.unique
  walk := H.walk
  polar := H.polar
  stack := H.stack
  shared := H.shared
  fork := H.fork

end Plans

/-- Sufficient local geometry statement for a prescribed pasting.
It suffices to realize one choice of plans on each embedded tree. -/
def PastingLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S →
    Nonempty (Plans R S) → ∃ G : Plans R S, Nonempty G.Geometry

theorem PastingLemma.assembly (h : PastingLemma) : AssemblyLemma := by
  intro a b P l R S ha hm emb plans
  obtain ⟨G,⟨H⟩⟩ := h a b P l R S ha hm emb ⟨plans.choose⟩
  exact ⟨G.Point,⟨H.development⟩⟩

theorem gilbert_pollak_of_pasting (geometry : PastingLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_assembly geometry.assembly

theorem pasting_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Nonempty (Plans R S) ∧ ∀ G : Plans R S, ¬ Nonempty G.Geometry := by
  obtain ⟨T,a,b,R,S,prime,ha,hm,fail,tree,plans,absent⟩ := assembly_obstruction h
  refine ⟨T,a,b,R,S,prime,ha,hm,fail,tree,⟨plans.choose⟩,?_⟩
  rintro G ⟨H⟩
  exact absent ⟨G.Point,⟨H.development⟩⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.positive
#print axioms GilbertPollak.Plane.Plans.glued
#print axioms GilbertPollak.Plane.Plans.Geometry.development
#print axioms GilbertPollak.Plane.gilbert_pollak_of_pasting
#print axioms GilbertPollak.Plane.pasting_obstruction
