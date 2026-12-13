module

public import GPProof.Sheets

/-!
# Cost comparison and gluing across sides
-/

@[expose] public section

/-! ## GilbertPollak -/
section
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
end
end

/-! ## Stars -/
section
/-! Local planar tests on the constructed family of triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Metric Filter
open scoped Classical Topology

variable {D : Type} {B : Sheets D} {x y : D} {K : Set ℂ}

/-- A test for a full disk or a half disk using just the images of the
tiles through x and their pairwise intersections. -/
structure Tiling (B : Sheets D) (x : D) (K : Set ℂ) where
  r : ℝ
  pos : 0 < r
  zero : 0 ∈ K
  cover : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∃ T ∈ B.tiles, x ∈ T ∧ B.p x + z ∈ B.p '' T
  meet : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ T ∈ B.tiles, x ∈ T → ∀ U ∈ B.tiles, x ∈ U →
    B.p x + z ∈ B.p '' T → B.p x + z ∈ B.p '' U → B.p x + z ∈ B.p '' (T ∩ U)
  bound : ∀ T ∈ B.tiles, x ∈ T → ∀ z ∈ ball (0 : ℂ) r, B.p x + z ∈ B.p '' T → z ∈ K

namespace Tiling
variable (H : B.Tiling x K)

theorem one (z : ℂ) (hz : z ∈ ball (0 : ℂ) H.r ∩ K) :
    ∃! y, B.Near x y ∧ B.p y = B.p x + z := by
  obtain ⟨T,ht,hx,y,hy,he⟩ := H.cover z hz
  refine ⟨y,⟨⟨T,ht,hx,hy⟩,he⟩,?_⟩
  rintro w ⟨⟨U,hu,hx',hw⟩,he'⟩
  obtain ⟨v,⟨hv,hv'⟩,eq⟩ := H.meet z hz T ht hx U hu hx' ⟨y,hy,he⟩ ⟨w,hw,he'⟩
  exact (B.injective U hu hw hv' (he'.trans eq.symm)).trans
    (B.injective T ht hv hy (eq.trans he.symm))

def lift (z : ℂ) :=
  if hz : z ∈ ball (0 : ℂ) H.r ∩ K then (H.one z hz).choose else x

theorem spec (z : ℂ) (hz : z ∈ ball (0 : ℂ) H.r ∩ K) :
    B.Near x (H.lift z) ∧ B.p (H.lift z) = B.p x + z := by
  rw [lift,dite_eq_left hz]
  exact (H.one z hz).choose_spec.1

def window : B.Window x K where
  r := H.r
  pos := H.pos
  lift := H.lift
  center := by
    obtain ⟨hn,he⟩ := H.spec 0 ⟨mem_ball_self H.pos,H.zero⟩
    exact (B.near_eq hn (by rw [he,add_zero])).symm
  locality z hz := (H.spec z hz).1
  dev z hz := (H.spec z hz).2
  unique z hz y hn he := (H.one z hz).unique ⟨hn,he⟩ (H.spec z hz)
  around := by
    rintro y ⟨T,ht,hx,hy⟩ hd
    exact H.bound T ht hx _ (by rwa [mem_ball,dist_zero_right,← dist_eq_norm])
      ⟨y,hy,by rw [add_sub_cancel]⟩

end Tiling

/-- Two points in a common convex tile have a straight lifted segment. -/
theorem edge_of_near (h : B.Near x y) : Nonempty (B.Edge x y) := by
  obtain ⟨T,ht,hx,hy⟩ := h
  have H (t : ℝ) : ∃ w ∈ T, t ∈ Icc (0 : ℝ) 1 → B.p w = B.p x + t • (B.p y - B.p x) := by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨w,hw,he⟩ := B.convex T ht (show B.p x ∈ B.p '' T from ⟨x,hx,rfl⟩)
        (show B.p y ∈ B.p '' T from ⟨y,hy,rfl⟩) (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)
      exact ⟨w,hw,fun _ => by rw [he]; module⟩
    · exact ⟨x,hx,fun hh => (h hh).elim⟩
  choose f hf he using H
  refine ⟨⟨f,B.injective T ht (hf 0) hx ?_,B.injective T ht (hf 1) hy ?_,
    ⟨T,ht,fun t _ => hf t⟩,he⟩⟩
  · rw [he 0 ⟨le_rfl,zero_le_one⟩,zero_smul,add_zero]
  · rw [he 1 ⟨zero_le_one,le_rfl⟩,one_smul,add_sub_cancel]

def direction (a b t : ℝ) : ℂ := ⟨Real.cos (a+b*t),Real.sin (a+b*t)⟩

theorem unit_direction (a b t : ℝ) : ‖direction a b t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simpa only [direction,sq,one_mul] using Real.cos_sq_add_sin_sq (a+b*t)

theorem direction_wedge (a b t w : ℝ) :
    wedge (direction a b t) (direction a b w) = Real.sin (b*(w-t)) := by
  rw [show b*(w-t) = a+b*w-(a+b*t) by ring,Real.sin_sub]
  simp only [direction,wedge]
  ring

theorem direction_order (a b t w : ℝ) (hb : 0 < b) (h : t < w) (hd : b*(w-t) < Real.pi) :
    0 < wedge (direction a b t) (direction a b w) := by
  rw [direction_wedge]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hb (sub_pos.mpr h)) hd

theorem local_direction (a b t : ℝ) (hb : 0 < b) :
    ∀ᶠ w in 𝓝 t, (t < w → 0 < wedge (direction a b t) (direction a b w)) ∧
      (w < t → wedge (direction a b t) (direction a b w) < 0) := by
  have h : Continuous (fun w : ℝ => b*(w-t)) := by fun_prop
  have g : Continuous (fun w : ℝ => b*(t-w)) := by fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds (show b*(t-t) < Real.pi by
    simpa using Real.pi_pos)), g.continuousAt.eventually (gt_mem_nhds
      (show b*(t-t) < Real.pi by simpa using Real.pi_pos))] with w hw hw'
  refine ⟨fun htw => direction_order _ _ _ _ hb htw hw,fun hwt => ?_⟩
  have hh := direction_order a b w t hb hwt hw'
  unfold wedge at *
  linarith

end GilbertPollak.Plane.Sheets


namespace GilbertPollak.Plane.Sheets
open Set Metric Filter
open scoped Classical Topology

variable {D : Type} {B : Sheets D} {x : D} {I : D → Prop} {F G : Set D}

/-- An unwrapped angular interval at a boundary mark. Each tile meets
the link in an interval narrower than a half turn, possibly empty.
There is no upper bound on the total angle b. -/
structure Sectors (B : Sheets D) (I : D → Prop) (x : D) (F G : Set D) where
  r : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < r
  turn : 0 < b
  lo : Set D → ℝ
  hi : Set D → ℝ
  small : ∀ T ∈ B.tiles, b * (hi T - lo T) < Real.pi
  origin : ∀ T ∈ B.tiles, lo T ≤ hi T → x ∈ T
  point : ∀ s ∈ Ioc 0 r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ y,
    B.p y = B.p x + s • direction a b t ∧
    (∀ T ∈ B.tiles, y ∈ T ↔ t ∈ Icc (lo T) (hi T)) ∧
    (t = 0 → y ∈ F) ∧ (t = 1 → y ∈ G) ∧ (t ∈ Ioo (0 : ℝ) 1 → I y)
  cover : ∀ T ∈ B.tiles, x ∈ T → ∀ y ∈ T, I y → dist (B.p y) (B.p x) < r →
    ∃ s ∈ Ioc 0 r, ∃ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc (lo T) (hi T) ∧
      B.p y = B.p x + s • direction a b t

namespace Sectors
variable (H : B.Sectors I x F G)

def lift (s t : ℝ) : D :=
  if h : s ∈ Ioc 0 H.r ∧ t ∈ Icc (0 : ℝ) 1 then (H.point s h.1 t h.2).choose else x

theorem spec {s t : ℝ} (hs : s ∈ Ioc 0 H.r) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.p (H.lift s t) = B.p x + s • direction H.a H.b t ∧
    (∀ T ∈ B.tiles, H.lift s t ∈ T ↔ t ∈ Icc (H.lo T) (H.hi T)) ∧
    (t = 0 → H.lift s t ∈ F) ∧ (t = 1 → H.lift s t ∈ G) ∧
      (t ∈ Ioo (0 : ℝ) 1 → I (H.lift s t)) := by
  rw [lift,dite_eq_left (And.intro hs ht)]
  exact (H.point s hs t ht).choose_spec

theorem distinct {s t w : ℝ} (hs : s ∈ Ioc 0 H.r)
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (lt : t < w)
    (eq : H.lift s t = H.lift s w) : False := by
  obtain ⟨T,hT,h⟩ := B.cover (H.lift s t)
  have ht' := ((H.spec hs ht).2.1 T hT).mp h
  have hw' := ((H.spec hs hw).2.1 T hT).mp (eq ▸ h)
  have he := (H.spec hs ht).1
  rw [eq,(H.spec hs hw).1] at he
  have same := smul_right_injective ℂ hs.1.ne' (add_left_cancel he)
  have hp := direction_order H.a H.b t w H.turn lt
    ((mul_le_mul_of_nonneg_left (sub_le_sub hw'.2 ht'.1) H.turn.le).trans_lt (H.small T hT))
  rw [same] at hp
  unfold wedge at hp
  linarith

theorem center (t : ℝ) : H.lift 0 t = x := by simp [lift]

def chart : B.FanChart I x F G where
  r := H.r
  pos := H.pos
  u := direction H.a H.b
  unit t _ := unit_direction _ _ _
  f := H.lift
  center t _ := H.center t
  dev s hs t ht := by
    rcases hs.1.eq_or_lt with rfl|hs'
    · rw [H.center,zero_smul,add_zero]
    · exact (H.spec ⟨hs',hs.2⟩ ht).1
  ray t ht := by
    obtain ⟨T,hT,h⟩ := B.cover (H.lift H.r t)
    have h' := ((H.spec ⟨H.pos,le_rfl⟩ ht).2.1 T hT).mp h
    refine ⟨T,hT,?_⟩
    intro s hs
    rcases hs.1.eq_or_lt with rfl|hs'
    · rw [H.center]
      exact H.origin T hT (h'.1.trans h'.2)
    · exact ((H.spec ⟨hs',hs.2⟩ ht).2.1 T hT).mpr h'
  cont := by
    have hh : direction H.a H.b = fun t =>
        (Real.cos (H.a + H.b*t) : ℂ) + (Real.sin (H.a + H.b*t) : ℂ) * Complex.I := by
      funext t
      exact (Complex.re_add_im (direction H.a H.b t)).symm
    rw [hh]
    fun_prop
  closed s hs T hT := by
    have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ H.lift s t ∈ T} =
        Icc 0 1 ∩ Icc (H.lo T) (H.hi T) := by
      ext t
      exact and_congr_right fun ht => (H.spec hs ht).2.1 T hT
    rw [he]
    exact isClosed_Icc.inter isClosed_Icc
  simple s hs := by
    intro t ht w hw he
    rcases lt_trichotomy t w with h|h|h
    · exact (H.distinct hs ht hw h he).elim
    · exact h
    · exact (H.distinct hs hw ht h he.symm).elim
  first s hs := (H.spec hs ⟨le_rfl,zero_le_one⟩).2.2.1 rfl
  last s hs := (H.spec hs ⟨zero_le_one,le_rfl⟩).2.2.2.1 rfl
  inward s hs t ht := (H.spec hs (Ioo_subset_Icc_self ht)).2.2.2.2 ht
  orientation t _ := (local_direction H.a H.b t H.turn).mono fun _ hw _ => hw
  covers := by
    refine ⟨H.r,H.pos,?_⟩
    rintro y ⟨T,hT,hx,hy⟩ hd hi
    obtain ⟨s,hs,t,ht,h,he⟩ := H.cover T hT hx y hy hi hd
    have hh := H.spec hs (Ioo_subset_Icc_self ht)
    exact ⟨s,hs,t,ht,B.injective T hT ((hh.2.1 T hT).mpr h) hy (hh.1.trans he.symm)⟩

end Sectors
end GilbertPollak.Plane.Sheets



namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Classical Topology

def Sheets.chord {D : Type} {B : Sheets D} {x y : D} (h : B.Near x y) : B.Edge x y :=
  Classical.choice (Sheets.edge_of_near h)

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Plans
variable (G : Plans R S)

/-- Sufficient local tests on the prescribed triangles. No topology,
continuous inverse, or parametrization of a link is input. -/
structure StarData where
  inside : G.Point → Prop
  interior : ∀ x, inside x → ∃ C : G.sheets.Tiling x Set.univ,
    ∀ T ∈ G.sheets.tiles, x ∈ T → ∀ y ∈ T, dist (G.sheets.p y) (G.sheets.p x) < C.r → inside y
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
  adj : ∀ w, G.sheets.Near (start w) (stop w)
  out : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → ¬ inside z
  half : ∀ w z, z ∈ (Sheets.chord (adj w)).pts →
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : G.sheets.Tiling z {v | 0 ≤ N v}),
      ∀ T ∈ G.sheets.tiles, z ∈ T → ∀ y ∈ T, dist (G.sheets.p y) (G.sheets.p z) < C.r →
        (inside y ↔ 0 < N (G.sheets.p y - G.sheets.p z)) ∧
        (inside y → 0 < wedge (G.sheets.p (stop w) - G.sheets.p (start w)) (G.sheets.p y - G.sheets.p (start w)))
  unmarked : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (Sheets.chord (adj w)).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → ∀ i, G.gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  sectors : ∀ m : ↥M, G.sheets.Sectors inside m
    (Sheets.chord (adj (start.symm m))).pts (Sheets.chord (adj (stop.symm m))).pts
  stack : ∀ i ≤ R.n, G.sheets.Stack inside {x | G.gap i x.val}
  shared : ∀ i j, R.E i j → G.sheets.Interval (I := inside) {x | G.gap i x.val ∧ G.gap j x.val}
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    ∃ x, inside x ∧ G.gap k x ∧ G.gap i x ∧ G.gap j x

variable {G}

def StarData.geometry (H : G.StarData) : G.Geometry where
  inside := H.inside
  charts x hx := by
    obtain ⟨C,h⟩ := H.interior x hx
    refine ⟨C.window,?_⟩
    intro z hz
    obtain ⟨⟨T,ht,hx,hy⟩,he⟩ := C.spec z ⟨hz,Set.mem_univ _⟩
    refine h T ht hx (C.lift z) hy ?_
    rw [he,dist_eq_norm,add_sub_cancel_left]
    exact (dist_zero_right z) ▸ (show dist z 0 < C.r from hz)
  meet := H.meet
  contact := H.contact
  M := H.M
  boundary := H.boundary
  terminal := H.terminal
  original := H.original
  sites := H.sites
  start := H.start
  stop := H.stop
  side w := Sheets.chord (H.adj w)
  out := H.out
  collar w z hz := by
    obtain ⟨N,hn,C,h⟩ := H.half w z hz
    refine ⟨N,hn,C.window,?_⟩
    intro v hv
    obtain ⟨⟨T,ht,hz,hy⟩,he⟩ := C.spec v hv
    have hd : dist (G.sheets.p (C.lift v)) (G.sheets.p z) < C.r := by
      rw [he,dist_eq_norm,add_sub_cancel_left]
      exact (dist_zero_right v) ▸ (show dist v 0 < C.r from hv.1)
    obtain ⟨hi,hw⟩ := h T ht hz _ hy hd
    rw [he,add_sub_cancel_left] at hi
    exact ⟨hi,fun hh => hw (hi.mpr hh)⟩
  unmarked := H.unmarked
  outer := H.outer
  label := H.label
  unique := H.unique
  walk := H.walk
  polar m := (H.sectors m).chart
  stack := H.stack
  shared := H.shared
  fork := H.fork

end Plans

/-- An alternative sufficient hypothesis. The final proof constructs
PastingLemma directly in Inequality.lean and does not require StarLemma. -/
def StarLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S →
    Nonempty (Plans R S) → ∃ G : Plans R S, Nonempty G.StarData

theorem StarLemma.pasting (h : StarLemma) : PastingLemma := by
  intro a b P l R S ha hm emb plans
  obtain ⟨G,⟨H⟩⟩ := h a b P l R S ha hm emb plans
  exact ⟨G,⟨H.geometry⟩⟩

theorem gilbert_pollak_of_stars (stars : StarLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_pasting stars.pasting

end GilbertPollak.Plane
end
end

/-! ## GluedSides -/
section
set_option autoImplicit false
noncomputable section

/-! Locate the possible contacts between different gap labels.
The assertion is about the actual quotient of all numbered triangles. -/
namespace GilbertPollak.Plane
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Gap
variable {s t : ℂ}

theorem Trail.indexed_step {L : List ℂ} (h : Trail S P a b L t)
    (p : ℕ → ℂ) (reg : ∀ i x, (b::L)[i]? = some x → p i = x) (n : ℕ) (hn : n < L.length) :
    Step S P (p n) (p (n+1)) := by
  induction h generalizing n p with
  | last => simp at hn
  | @step a b c t L edge corner rest ih =>
    cases n with
    | zero =>
      rw [reg 0 b rfl,reg 1 c rfl]
      exact rest.first
    | succ n =>
      exact ih (fun i => p (i+1)) (fun i x hg => reg (i+1) x (by simpa using hg)) n
        (by simpa using hn)

theorem Plan.step (G : Plan S P s t) (u v : ℕ)
    (h : (u = G.last ∧ v = 0) ∨ (u < G.C.inner.length ∧ v = u + 1)) :
    Step S P (G.pos u) (G.pos v) := by
  rcases h with ⟨rfl,rfl⟩|⟨hu,rfl⟩
  · rw [show G.pos G.last = s from G.slots.first.1,G.slots.first.2]
    exact G.C.trail.first
  · exact G.C.trail.indexed_step G.pos (fun i x hi => by
      simpa only [zero_add] using G.slots.2.1 i x hi) u hu

theorem Plan.exterior (G : Plan S P s t) (hs : s ∈ P) (u : ℕ)
    (hu : G.C.inner.length ≤ u) (hl : u ≤ G.last) : G.pos u ∈ P := by
  let k := G.last - u
  have hk : k < (s :: G.C.outside).length := by
    simp only [List.length_cons,k,last] at *
    omega
  have he := G.slots.2.2 k _ (List.getElem?_eq_getElem hk)
  change G.pos (G.last - k) = _ at he
  rw [show G.last - k = u by unfold k; omega] at he
  rw [he]
  rcases List.mem_cons.mp (List.getElem_mem hk) with ht|ht
  · rwa [ht]
  · exact G.C.marked _ ht

end Gap

namespace Plans
variable (G : Plans R S)

theorem bank_step {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    Gap.Step S (insert a P) (G.site x d) (G.site x (d+1)) :=
  (G x.1).step _ _ h

theorem cross_tree {x y : G.Index} {z : ℂ} (ne : x.1 ≠ y.1) (h : z ∈ G.common x y) :
    z ∈ S := by
  obtain ⟨d,e,hp,hz⟩ := G.mem_common.mp h
  have hb := (hp.2.2.resolve_left (fun f => ne f.1)).2.1
  exact (G.bank_step hb).sub hz

/-- Every inter-gap contact requires an elementary bank identification
at this same point. Indirect identifications at vertices are allowed. -/
theorem crossing {i j : ℕ} {u : G.Point} (hi : G.gap i u) (hj : G.gap j u) (ne : i ≠ j) :
    ∃ x y : G.Index, x.1.val = i ∧ y.1.val ≠ i ∧ u ∈ G.seams.part x ∧
      u ∈ G.seams.part y ∧ G.seams.pos u ∈ G.common x y := by
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := hj
  have h : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx',hy'⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x y := h.2
  obtain ⟨v,hv,w,hw,hvw⟩ :=
    linked {v | v.1.val = i ∧ u ∈ G.seams.part v} ⟨hx,hx'⟩
      (fun e => ne (Eq.trans (Eq.symm e.1) hy))
  have hw' : u ∈ G.seams.part w := by
    change w ∈ u.val.2
    rw [G.seams.incident hv.2]
    exact G.pasting.glued_pair hvw
  exact ⟨v,w,hv.1,fun e => hw ⟨e,hw'⟩,hv.2,hw',hvw⟩

theorem meet_on_tree {i j : ℕ} {u : G.Point} (hi : G.gap i u) (hj : G.gap j u)
    (ne : i ≠ j) : G.sheets.p u ∈ S := by
  obtain ⟨x,y,hx,hy,_,_,h⟩ := G.crossing hi hj ne
  exact G.cross_tree (fun e => hy ((congrArg Fin.val e).symm.trans hx)) h

def outside (x : G.Index) (d : Fin 3) : Prop :=
  (G x.1).C.inner.length ≤ G.slot x d ∧ G.slot x (d+1) = G.slot x d + 1 ∧
  G.slot x (d+1) ≤ (G x.1).last

theorem outside_terminals {x : G.Index} {d : Fin 3} (h : G.outside x d) :
    G.site x d ∈ insert a P ∧ G.site x (d+1) ∈ insert a P := by
  have hi := Nat.le_of_lt_succ x.1.isLt
  have hs := R.site_mem (show Network.nextMark R.n x.1 ≤ R.n by
    unfold Network.nextMark
    split <;> omega)
  rcases h with ⟨hu,he,hl⟩
  exact ⟨(G x.1).exterior hs _ hu (by omega),(G x.1).exterior hs _ (by omega) hl⟩

end Plans
end GilbertPollak.Plane


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem dart_in {q : Gap.Face} {L : List Gap.Face} (h : q ∈ L) :
    (q.1,q.2.1) ∈ Gap.darts L ∧ (q.2.1,q.2.2) ∈ Gap.darts L ∧
      (q.2.2,q.1) ∈ Gap.darts L := by
  induction L with
  | nil => simp at h
  | cons r L ih =>
    rcases List.mem_cons.mp h with rfl|g
    · simp [Gap.darts]
    · obtain ⟨h₁,h₂,h₃⟩ := ih g
      simp [Gap.darts,h₁,h₂,h₃]

private theorem area_sum (a b c d : ℂ) {u v : ℝ} (h : u+v=1) :
    area a b (u • c + v • d) = u * area a b c + v * area a b d := by
  rw [show u = 1-v by linarith]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem on_side {a b z : ℂ} (h : z ∈ segment ℝ a b) : area a b z = 0 := by
  obtain ⟨u,v,_,_,he,rfl⟩ := h
  rw [area_sum _ _ _ _ he]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

private theorem off_sides {a b c z : ℂ} (ht : 0 < area a b c)
    (h : z ∈ openSegment ℝ a b) : 0 < area b c z ∧ 0 < area c a z := by
  obtain ⟨u,v,hu,hv,he,rfl⟩ := h
  have ha : area b c b = 0 := by simp [area,wedge]
  have hb : area c a a = 0 := by unfold area wedge; ring
  rw [area_sum _ _ _ _ he,area_sum _ _ _ _ he,ha,hb,mul_zero,mul_zero,add_zero,zero_add]
  rw [← cycle a b c,cycle c a b]
  exact ⟨mul_pos hu ht,mul_pos hv ht⟩

namespace Plans
variable (G : Plans R S)

theorem dart (x : G.Index) (d : Fin 3) :
    (G.slot x d,G.slot x (d+1)) ∈ Gap.darts (G x.1).faces := by
  have hh := dart_in (q := G.face x) (L := (G x.1).faces) (List.get_mem _ x.2)
  fin_cases d
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem outside_free {x : G.Index} {d : Fin 3} (h : G.outside x d) (y : G.Index) (e : Fin 3) :
    ¬ G.Match x y d e := by
  rintro ⟨_,_,⟨he,h₁,h₂⟩|⟨_,h₃,_⟩⟩
  · have hm := G.dart y e
    rw [← he,← h₁,← h₂] at hm
    exact (((G x.1).incidence.2 _ _).mpr (.inl ⟨Nat.zero_le _,h.2⟩)).2 hm
  · unfold bank at h₃
    unfold outside at h
    omega

theorem cyclic (x : G.Index) (d : Fin 3) :
    0 < area (G.site x d) (G.site x (d+1)) (G.site x (d+2)) := by
  have H := G.positive x
  fin_cases d
  · exact H
  · rw [cycle] at H
    exact H
  · rw [cycle,cycle] at H
    exact H

theorem side_index {x : G.Index} {z : ℂ} {d e : Fin 3}
    (h : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (g : z ∈ segment ℝ (G.site x e) (G.site x (e+1))) : e = d := by
  obtain ⟨h₁,h₂⟩ := off_sides (G.cyclic x d) h
  have he := on_side g
  have tr : ∀ i j : Fin 3, j = i ∨ (j = i+1 ∧ j+1 = i+2) ∨ (j = i+2 ∧ j+1 = i) := by decide
  rcases tr d e with h|⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact h
  · rw [g₂,g₁] at he
    exact (h₁.ne' he).elim
  · rw [g₂,g₁] at he
    exact (h₂.ne' he).elim

/-- On an open exposed side, *every* incident tile is the original
triangle, even in the presence of arbitrary overlapping images. -/
theorem exposed_single {x y : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (hy : u ∈ G.seams.part y) : y = x := by
  by_contra hn
  have hh : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx,hy⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
  obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl hn
  have hv' : v = x := hv
  subst v
  obtain ⟨e,f,hp,he⟩ := G.mem_common.mp hw
  have eq := G.side_index hz he
  subst e
  exact G.outside_free h w f hp

theorem exposed_label {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (i : ℕ) (g : G.gap i u) : i = x.1.val := by
  obtain ⟨y,rfl,hy⟩ := g
  rw [G.exposed_single h hx hz hy]

end Plans
end GilbertPollak.Plane


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem to_triangle {U : Set ℂ} {a b c z : ℂ} (cv : Convex ℝ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hg : 0 ≤ area a b z) (hu : 0 < area b c z) (hv : 0 < area c a z) : z ∈ U := by
  let u := area b c z
  let v := area c a z
  let w := area a b z
  have he : u • a + v • b + w • c = (u+v+w) • z := by
    apply Complex.ext <;>
      simp only [u,v,w,area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hp : 0 < u+v := add_pos hu hv
  have hs : 0 < u+v+w := add_pos_of_pos_of_nonneg hp hg
  have hy : (u+v)⁻¹ • (u • a + v • b) ∈ U := by
    rw [smul_add,smul_smul,smul_smul]
    exact cv ha hb (mul_nonneg (inv_nonneg.mpr hp.le) hu.le)
      (mul_nonneg (inv_nonneg.mpr hp.le) hv.le) (by rw [← mul_add,inv_mul_cancel₀ hp.ne'])
  have ht := cv hy hc (mul_nonneg (inv_nonneg.mpr hs.le) hp.le)
      (mul_nonneg (inv_nonneg.mpr hs.le) hg) (by rw [← mul_add,inv_mul_cancel₀ hs.ne'])
  change ((u+v+w)⁻¹ * (u+v)) • _ + ((u+v+w)⁻¹ * w) • c ∈ U at ht
  rw [mul_smul,mul_smul,smul_inv_smul₀ hp.ne',← smul_add,he,inv_smul_smul₀ hs.ne'] at ht
  exact ht

namespace Plans
variable (G : Plans R S)

theorem side_support (x : G.Index) (d : Fin 3) {z : ℂ} (hz : z ∈ G.triangle x) :
    0 ≤ area (G.site x d) (G.site x (d+1)) z := by
  let a := G.site x d
  let b := G.site x (d+1)
  have hc : Convex ℝ {y | 0 ≤ area a b y} := by
    intro u hu v hv s t hs ht he
    change 0 ≤ area a b (s • u + t • v)
    rw [area_sum _ _ _ _ he]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
  have sub : range (G.site x) ⊆ {y | 0 ≤ area a b y} := by
    rintro _ ⟨e,rfl⟩
    change 0 ≤ area a b (G.site x e)
    have tr : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
    rcases tr d e with h|h|h
    · rw [h]; change 0 ≤ area a b a; simp [area,wedge]
    · rw [h]; change 0 ≤ area a b b; unfold area wedge; exact le_of_eq (by ring)
    · rw [h]; exact (G.cyclic x d).le
  exact convexHull_min sub hc hz

theorem side_local {x : G.Index} {d : Fin 3} {z : ℂ}
    (h : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    ∀ᶠ w in 𝓝 z, w ∈ G.triangle x ↔ 0 ≤ area (G.site x d) (G.site x (d+1)) w := by
  obtain ⟨hl,hr⟩ := off_sides (G.cyclic x d) h
  filter_upwards [Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hl, Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hr] with w hw hw'
  exact ⟨G.side_support x d,fun hg => to_triangle (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (mem_range_self d)) (subset_convexHull ℝ _ (mem_range_self (d+1)))
    (subset_convexHull ℝ _ (mem_range_self (d+2))) hg hw hw'⟩

theorem tile_image (x : G.Index) :
    G.sheets.p '' G.seams.part x = G.triangle x :=
  (G.seams.image x).trans (G.pasting.glued_tile x)

theorem exposed_tile {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    {T : Set G.Point} (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) :
    T = G.seams.part x := by
  obtain ⟨y,rfl⟩ := ht
  rw [G.exposed_single h hx hz hu]

def formAlong (a b : ℂ) : ℂ →L[ℝ] ℝ :=
  (b-a).re • Complex.imCLM - (b-a).im • Complex.reCLM

theorem along_shift (a b z w : ℂ) (h : area a b z = 0) :
    area a b (z+w) = formAlong a b w := by
  change area a b (z+w) = wedge (b-a) w
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at *
  linarith

theorem formAlong_ne (x : G.Index) (d : Fin 3) :
    formAlong (G.site x d) (G.site x (d+1)) ≠ 0 := by
  intro he
  have hp := G.cyclic x d
  change 0 < formAlong (G.site x d) (G.site x (d+1)) (G.site x (d+2) - G.site x d) at hp
  rw [he] at hp
  exact lt_irrefl (0 : ℝ) hp

/-- At every open exterior side the computed family has a planar
half-disk chart, with the half-plane determined by the oriented side. -/
theorem exposed_half {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u {w | 0 ≤ formAlong (G.site x d) (G.site x (d+1)) w}) := by
  have he := on_side (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp (G.side_local hz)
  have eq (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      G.sheets.p u + w ∈ G.sheets.p '' G.seams.part x ↔
        0 ≤ formAlong (G.site x d) (G.site x (d+1)) w := by
    have hd : dist (G.seams.pos u + w) (G.seams.pos u) < r := by
      rwa [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
    rw [G.tile_image]
    exact (hl hd).trans (by rw [along_shift _ _ _ _ he])
  refine ⟨⟨r,hr,by simp,?_,?_,?_⟩⟩
  · intro w hw
    exact ⟨_,mem_range_self x,hx,(eq w hw.1).mpr hw.2⟩
  · intro w hw T ht hu U hv hy ht' _
    have et := G.exposed_tile h hx hz ht hu
    have eu := G.exposed_tile h hx hz hv hy
    rwa [eu,← et,inter_self]
  · intro T ht hu w hw hmem
    rw [G.exposed_tile h hx hz ht hu] at hmem
    exact (eq w hw).mp hmem

end Plans
end GilbertPollak.Plane


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem side_near {a b c z : ℂ} (ht : 0 < area a b c)
    (hz : z ∈ openSegment ℝ a b) :
    ∀ᶠ w in 𝓝 z, area a b w = 0 → w ∈ segment ℝ a b := by
  obtain ⟨hl,hr⟩ := off_sides ht hz
  filter_upwards [Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hl,Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hr] with w hw hw'
  intro h
  have he : area b c w • a + area c a w • b + area a b w • c =
      (area b c w + area c a w + area a b w) • w := by
    apply Complex.ext <;>
      simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  rw [h,zero_smul,add_zero,add_zero] at he
  apply openSegment_subset_segment ℝ a b
  apply mem_openSegment_iff_div.mpr
  refine ⟨_,_,hw,hw',?_⟩
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,he,
    inv_smul_smul₀ (add_pos hw hw').ne']

namespace Plans
variable (G : Plans R S)

def Only (x : G.Index) (d : Fin 3) (y : G.Index) : Prop :=
  ∀ v e, G.Match x v d e → v = y

private theorem next_tile {x y w : G.Index} {d : Fin 3} {z : ℂ}
    (hx : G.Only x d y) (hz : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (hw : z ∈ G.common x w) : w = y := by
  obtain ⟨e,f,hp,he⟩ := G.mem_common.mp hw
  have eq := G.side_index hz he
  subst e
  exact hx _ _ hp

/-- Pairwise uniqueness excludes a third tile at any open seam. -/
theorem paired_tiles {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    {T : Set G.Point} (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) :
    T = G.seams.part x ∨ T = G.seams.part y := by
  obtain ⟨w,rfl⟩ := ht
  by_cases hw : w ∈ ({x,y} : Set G.Index)
  · rcases mem_insert_iff.mp hw with hh | hh
    · exact .inl (congrArg _ hh)
    · exact .inr (congrArg _ (show w = y from hh))
  have hh : G.seams.pos u ∈ G.seams.seam x w := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx,hu⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x w := hh.2
  obtain ⟨v,hv,k,hk,hp⟩ := linked {x,y} (mem_insert _ _) hw
  exfalso
  apply hk
  rcases mem_insert_iff.mp hv with he | he
  · subst v
    rw [G.next_tile h hz hp]
    simp
  · have eq : v = y := he
    subst v
    rw [m.1,m.2.1,openSegment_symm] at hz
    rw [G.next_tile g hz hp]
    simp

/-- The asserted local disk at an open edge follows from the actual
side matching, as soon as the two opposite partners are unique. -/
theorem paired_full {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u Set.univ) := by
  have hz' : G.seams.pos u ∈ openSegment ℝ (G.site y e) (G.site y (e+1)) := by
    rwa [m.1,m.2.1,openSegment_symm] at hz
  have hy : u ∈ G.seams.part y := by
    change y ∈ u.val.2
    rw [G.seams.incident hx]
    exact G.pasting.glued_pair (G.mem_common.mpr ⟨d,e,m,openSegment_subset_segment ℝ _ _ hz⟩)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp
    ((G.side_local hz).and ((G.side_local hz').and (side_near (G.cyclic x d) hz)))
  have near (v : ℂ) (hv : v ∈ ball (0 : ℂ) r) :
      dist (G.seams.pos u + v) (G.seams.pos u) < r := by
    rwa [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
  have sub (v : ℂ) (hv : v ∈ ball (0 : ℂ) r)
      (hx' : G.sheets.p u + v ∈ G.sheets.p '' G.seams.part x)
      (hy' : G.sheets.p u + v ∈ G.sheets.p '' G.seams.part y) :
      G.sheets.p u + v ∈ G.sheets.p '' (G.seams.part x ∩ G.seams.part y) := by
    rw [G.tile_image] at hx' hy'
    obtain ⟨h₁,h₂,h₃⟩ := hl (near v hv)
    have ha := h₁.mp hx'
    have hb := h₂.mp hy'
    rw [← m.1,← m.2.1,Gap.reverse] at hb
    exact G.glued m (h₃ (by linarith))
  refine ⟨⟨r,hr,mem_univ _,?_,?_,fun _ _ _ _ _ _ => mem_univ _⟩⟩
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := hl (near v hv.1)
    rcases le_total 0 (area (G.site x d) (G.site x (d+1)) (G.seams.pos u + v)) with hpos|hneg
    · refine ⟨_,mem_range_self x,hx,?_⟩
      rw [G.tile_image]
      exact h₁.mpr hpos
    · refine ⟨_,mem_range_self y,hy,?_⟩
      rw [G.tile_image]
      apply h₂.mpr
      rw [← m.1,← m.2.1,Gap.reverse]
      exact neg_nonneg.mpr hneg
  · intro v hv T ht hu U hu' hu'' hT hU
    rcases G.paired_tiles m h g hx hz ht hu with rfl|rfl <;>
      rcases G.paired_tiles m h g hx hz hu' hu'' with rfl|rfl
    · rwa [inter_self]
    · exact sub v hv.1 hT hU
    · rw [inter_comm]; exact sub v hv.1 hU hT
    · rwa [inter_self]

end Plans
end GilbertPollak.Plane


namespace GilbertPollak.Plane
open scoped Classical
open Set Gap

/-- An oriented pair determines its triangle occurrence, even if the
coordinates of several occurrences agree. -/
private theorem dart_index (F : List Gap.Face) (h : (Gap.darts F).Nodup)
    (i j : Fin F.length) (q : ℕ × ℕ)
    (hi : q ∈ Gap.darts [F.get i]) (hj : q ∈ Gap.darts [F.get j]) : i = j := by
  induction F with
  | nil => exact Fin.elim0 i
  | cons f F ih =>
    have he : Gap.darts (f::F) = Gap.darts [f] ++ Gap.darts F := rfl
    rw [he,List.nodup_append] at h
    have sub (n : Fin F.length) (hn : q ∈ Gap.darts [F.get n]) : q ∈ Gap.darts F := by
      have hh := dart_in (List.get_mem F n)
      simp only [Gap.darts,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    refine Fin.cases ?_ (fun u => ?_) i hi
    · intro hi
      refine Fin.cases ?_ (fun v => ?_) j hj
      · exact fun _ => rfl
      · exact fun hv => (h.2.2 q hi q (sub v hv) rfl).elim
    · intro hu
      refine Fin.cases ?_ (fun v => ?_) j hj
      · exact fun hj => (h.2.2 q hj q (sub u hu) rfl).elim
      · exact fun hv => congrArg Fin.succ (ih h.2.1 u v hu hv)

namespace Plans
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem one_dart (x : G.Index) (d : Fin 3) :
    (G.slot x d,G.slot x (d+1)) ∈ Gap.darts [G.face x] := by
  have hh := dart_in (q := G.face x) (L := [G.face x]) (by simp)
  fin_cases d
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem same_index {x y : G.Index} {d e : Fin 3}
    (hi : x.1 = y.1) (h₁ : G.slot x d = G.slot y e)
    (h₂ : G.slot x (d+1) = G.slot y (e+1)) : x = y := by
  have hm := G.one_dart x d
  rw [h₁,h₂] at hm
  have hn := G.one_dart y e
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i = j at hi
  subst j
  have he := dart_index (G i).faces (G i).incidence.1 u v _ hm hn
  rw [he]

theorem diagonal_only {x y : G.Index} {d e : Fin 3}
    (m : G.Match x y d e) (hi : x.1 = y.1) : G.Only x d y := by
  have hh := m.2.2.resolve_right (fun k => k.1 hi)
  have rev := G.dart y e
  rw [← hi,← hh.2.1,← hh.2.2] at rev
  have nb : ¬ G.bank x d := by
    intro hb
    have border : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1)) := by
      rcases hb with hl|⟨hlt,he⟩
      · exact .inr hl
      · exact .inl ⟨Nat.zero_le _,he,by unfold Gap.Plan.last; omega⟩
    exact (((G x.1).incidence.2 _ _).mpr border).2 rev
  intro v f hv
  obtain ⟨h₁,h₂,h₃⟩ := hv.2.2.resolve_right (fun k => nb k.2.1)
  exact G.same_index (d := f) (e := e) (h₁.symm.trans hi)
    (h₃.symm.trans hh.2.2) (h₂.symm.trans hh.2.1)

/-- The chart conclusion at matched interior diagonals has no partner
uniqueness hypothesis. -/
theorem diagonal_full {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (hi : x.1 = y.1)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u Set.univ) :=
  G.paired_full m (G.diagonal_only m hi) (G.diagonal_only (G.reverse m) hi.symm) hx hz

end Plans
end GilbertPollak.Plane


namespace GilbertPollak.Plane.Plans
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

/-- At a point strictly to the left of all three darts the triangle is
the only incident tile and itself supplies a disk. -/
theorem face_full {x : G.Index} {u : G.Point} (hx : u ∈ G.seams.part x)
    (hz : ∀ d : Fin 3, 0 < area (G.site x d) (G.site x (d+1)) (G.seams.pos u)) :
    Nonempty (G.sheets.Tiling u Set.univ) := by
  have one (T : Set G.Point) (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) : T = G.seams.part x := by
    obtain ⟨y,rfl⟩ := ht
    by_cases h : y = x
    · rw [h]
    have hh : G.seams.pos u ∈ G.seams.seam x y := by
      rw [← G.seams.intersection]
      exact ⟨u,⟨hx,hu⟩,rfl⟩
    have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
    obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl h
    have hv' : v = x := hv
    subst v
    obtain ⟨d,_,_,he⟩ := G.mem_common.mp hw
    exact ((hz d).ne' (on_side he)).elim
  have near (d : Fin 3) : ∀ᶠ z in 𝓝 (G.seams.pos u),
      0 < area (G.site x d) (G.site x (d+1)) z :=
    Tendsto.eventually_lt tendsto_const_nhds (area_continuous _ _).continuousAt (hz d)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp ((near 0).and ((near 1).and (near 2)))
  refine ⟨⟨r,hr,mem_univ _,?_,?_,fun _ _ _ _ _ _ => mem_univ _⟩⟩
  · intro w hw
    have hd : dist (G.seams.pos u + w) (G.seams.pos u) < r := by
      rw [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
      exact hw.1
    obtain ⟨h₁,h₂,h₃⟩ := hl hd
    refine ⟨_,mem_range_self x,hx,?_⟩
    rw [G.tile_image]
    exact to_triangle (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))) h₁.le h₂ h₃
  · intro w hw T ht hu U hv hy ht' _
    rwa [one U hv hy,← one T ht hu,inter_self]

end GilbertPollak.Plane.Plans
end
end
