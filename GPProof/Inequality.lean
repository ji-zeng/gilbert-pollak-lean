module

public import GPProof.Sectors

/-!
# The planar inequality and the transfer to Cartesian coordinates
-/

@[expose] public section

/-! ## Inequality -/
section
/-!
The planar Gilbert–Pollak inequality.

The earlier sufficient condition PastingLemma is discharged by the
actual contour construction. The final statement has no geometric
hypotheses and quantifies over all finite subsets of the plane.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable {f : ℕ → List ℂ}

def Plans.buildGeometry (G : Plans R S) (T : RootTrace R S f)
    (hf : G.Follows f) (ha : a ∉ P) : G.Geometry := by
  let reg := G.regular T hf
  let hs := G.simple_of_trace T hf
  let hp := G.pairs_of_trace T hf
  let H := G.rim ha reg
  exact {
    inside := G.inside
    charts := G.charts hs hp (fun _ _ h => G.junction_fan T hf reg h)
    meet := G.gap_meet T hf reg
    contact := G.contact T hf reg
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
    polar := H.polar ha reg hs hp
    stack := G.stack reg hs hp
    shared := G.shared T hf reg
    fork := G.triple_point T hf reg
  }

/-- Each embedded layout admits a suitable pasting. -/
theorem pasting : PastingLemma := by
  intro a b P l R S ha hm embedded _
  obtain ⟨f,G,T,hf⟩ := R.traced_plans embedded hm
  exact ⟨G,⟨G.buildGeometry T hf ha⟩⟩

theorem assembly : AssemblyLemma := pasting.assembly

/-- For every finite terminal set in the Euclidean plane, allowing
Steiner vertices saves at most a fraction 1 − √3/2 of the MST length. -/
theorem gilbert_pollak (T : Finset ℂ) :
    Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_pasting pasting T

theorem conjecture : Conjecture := gilbert_pollak

end GilbertPollak.Plane
end
end

/-! ## Networks -/
section
/-!
A second statement using only ordinary finite reachability and length.
Graph edges may be traversed in either direction. A tree is connected
and has no edge whose endpoints remain connected after its deletion.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Relation
open scoped Classical

def LinkedBy (F : Graph) (x y : ℂ) : Prop :=
  ReflTransGen (fun u v => (u,v) ∈ F ∨ (v,u) ∈ F) x y

def Spans (P : Finset ℂ) (F : Graph) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, LinkedBy F x y

def TreeOn (P : Finset ℂ) (F : Graph) : Prop :=
  F ⊆ P ×ˢ P ∧ Spans P F ∧ ∀ e ∈ F, ¬ LinkedBy (F.erase e) e.1 e.2

variable {P : Finset ℂ} {F : Graph} {x y : ℂ}

theorem LinkedBy.constant (h : LinkedBy F x y) (c : ℂ → ℤ)
    (hc : ∀ e ∈ F, c e.1 = c e.2) : c x = c y := by
  induction h with
  | refl => rfl
  | tail _ edge ih =>
    rcases edge with edge|edge
    · exact ih.trans (hc _ edge)
    · exact ih.trans (hc _ edge).symm

/-- Integer colorings detect exactly the connected components. -/
theorem joins_iff_spans : Joins P F ↔ Spans P F := by
  constructor
  · intro h x hx y hy
    let c (v : ℂ) : ℤ := if LinkedBy F x v then 1 else 0
    have hc (e : ℂ × ℂ) (he : e ∈ F) : c e.1 = c e.2 := by
      have iff : LinkedBy F x e.1 ↔ LinkedBy F x e.2 :=
        ⟨fun g => ReflTransGen.tail g (.inl he),fun g => ReflTransGen.tail g (.inr he)⟩
      simp only [c,iff]
    have eq := h c hc x hx y hy
    by_contra hn
    have hxx : LinkedBy F x x := .refl
    simp [c,hxx,hn] at eq
  · intro h c hc x hx y hy
    exact (h x hx y hy).constant c hc

/-- A shortest connected terminal graph may be chosen to be a tree.
Minimizing the edge count secondarily also handles zero-length loops. -/
theorem minimum_tree (P : Finset ℂ) : ∃ T : Graph, TreeOn P T ∧ len T = mst P := by
  obtain ⟨F,sub,conn,minimal⟩ := mst_attained P
  let choices := F.powerset.filter (Joins P)
  have ne : choices.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),conn⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image choices Finset.card ne
  obtain ⟨hf,hj⟩ := mem_filter.mp ht
  have htF := mem_powerset.mp hf
  have htP := Subset.trans htF sub
  refine ⟨T,⟨htP,joins_iff_spans.mp hj,?_⟩,
    le_antisymm ((len_mono htF).trans_eq minimal) (mst_le htP hj)⟩
  intro e he alt
  have hj' : Joins P (T.erase e) := by
    intro c hc
    apply hj c
    intro f h
    by_cases hfe : f = e
    · subst f
      exact alt.constant c hc
    · exact hc f (mem_erase.mpr ⟨hfe,h⟩)
  have hsmall := hmin (T.erase e) (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) htF),hj'⟩)
  exact (card_erase_lt_of_mem he).not_ge hsmall

/-- A single minimum spanning tree on the terminals obeys the bound
against every network connecting them, with arbitrary auxiliary points. -/
theorem network_comparison (P : Finset ℂ) :
    ∃ T : Graph, TreeOn P T ∧
      (∀ U : Graph, TreeOn P U → len T ≤ len U) ∧
      ∀ F : Graph, Spans P F → Real.sqrt 3 / 2 * len T ≤ len F := by
  obtain ⟨T,ht,he⟩ := minimum_tree P
  refine ⟨T,ht,?_,?_⟩
  · intro U hu
    rw [he]
    exact mst_le hu.1 (joins_iff_spans.mpr hu.2.1)
  · intro F hF
    rw [he]
    exact (gilbert_pollak P).trans (steiner_le (joins_iff_spans.mpr hF))

/-- Standalone form without project-specific definitions in the type.
The spanning tree may be chosen before the competing network. -/
theorem gilbert_pollak_explicit (P : Finset ℂ) :
    ∃ T : Finset (ℂ × ℂ), T ⊆ P ×ˢ P ∧
      (∀ x ∈ P, ∀ y ∈ P, ReflTransGen (fun u v => (u,v) ∈ T ∨ (v,u) ∈ T) x y) ∧
      (∀ e ∈ T, ¬ ReflTransGen (fun u v =>
        (u,v) ∈ T.erase e ∨ (v,u) ∈ T.erase e) e.1 e.2) ∧
      ∀ F : Finset (ℂ × ℂ),
        (∀ x ∈ P, ∀ y ∈ P, ReflTransGen (fun u v => (u,v) ∈ F ∨ (v,u) ∈ F) x y) →
        Real.sqrt 3 / 2 * (∑ e ∈ T, dist e.1 e.2) ≤ ∑ e ∈ F, dist e.1 e.2 := by
  obtain ⟨T,⟨sub,connected,tree⟩,_,bound⟩ := network_comparison P
  exact ⟨T,sub,connected,tree,bound⟩

end GilbertPollak.Plane
end
end

/-! ## audit/Transfer -/
section
/-! Transport the minimum tree and the comparison with every network
to the separately elaborated statement in real Cartesian coordinates. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollakAudit
open Finset Relation GilbertPollak.Plane
open scoped Classical

def pt : Point ≃ ℂ where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

def edge : Point × Point ≃ ℂ × ℂ := Equiv.prodCongr pt pt
def graph (F : Network) : Graph := F.map edge.toEmbedding
def sites (P : Finset Point) : Finset ℂ := P.map pt.toEmbedding

theorem lengths (F : Network) : len (graph F) = length F := by
  unfold len graph length
  rw [sum_map]
  apply sum_congr rfl
  intro e _
  exact Complex.dist_eq_re_im _ _

variable {F : Network} {P : Finset Point}

theorem paths (x y : Point) :
    reachable F x y ↔ LinkedBy (graph F) (pt x) (pt y) := by
  let R := fun u v : Point => (u,v) ∈ F ∨ (v,u) ∈ F
  let S := fun u v : ℂ => (u,v) ∈ graph F ∨ (v,u) ∈ graph F
  have move (u v : Point) : (pt u,pt v) ∈ graph F ↔ (u,v) ∈ F :=
    mem_map' edge.toEmbedding (a := (u,v)) (s := F)
  have back (u v : ℂ) : (u,v) ∈ graph F → (pt.symm u,pt.symm v) ∈ F :=
    (move (pt.symm u) (pt.symm v)).mp
  constructor
  · exact ReflTransGen.lift (r := R) (p := S) pt
      (fun u v h => h.imp (move u v).mpr (move v u).mpr) x y
  · exact ReflTransGen.lift (r := S) (p := R) pt.symm
      (fun u v h => h.imp (back u v) (back v u)) (pt x) (pt y)

theorem spanning : connects P F ↔ Spans (sites P) (graph F) := by
  constructor
  · intro h x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact (paths u v).mp (h u hu v hv)
  · intro h x hx y hy
    exact (paths x y).mpr (h _ (mem_map_of_mem pt.toEmbedding hx) _ (mem_map_of_mem pt.toEmbedding hy))

theorem trees : tree P F ↔ TreeOn (sites P) (graph F) := by
  have inside (e : Point × Point) :
      edge e ∈ sites P ×ˢ sites P ↔ e ∈ P ×ˢ P := by
    rw [mem_product, mem_product]
    exact and_congr (mem_map' pt.toEmbedding) (mem_map' pt.toEmbedding)
  have cut (e : Point × Point) :
      reachable (F.erase e) e.1 e.2 ↔
      LinkedBy ((graph F).erase (edge e)) (edge e).1 (edge e).2 := by
    have eq : graph (F.erase e) = (graph F).erase (edge e) :=
      map_erase edge.toEmbedding F e
    rw [← eq]
    exact paths _ _
  constructor
  · rintro ⟨sub,conn,minimal⟩
    refine ⟨?_,spanning.mp conn,?_⟩
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact (inside e).mpr (sub he)
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact fun h => minimal e he ((cut e).mpr h)
  · rintro ⟨sub,conn,minimal⟩
    exact ⟨fun {e} he => (inside e).mp (sub (mem_map_of_mem edge.toEmbedding he)),spanning.mpr conn,
      fun e he h => minimal _ (mem_map_of_mem edge.toEmbedding he) ((cut e).mp h)⟩

theorem verified : Statement := by
  intro P
  obtain ⟨T,ht,hmin,hbound⟩ := network_comparison (sites P)
  let U := T.map edge.symm.toEmbedding
  have eq : graph U = T := by
    ext e
    exact (mem_map' edge.toEmbedding (a := edge.symm e) (s := U)).trans
      (mem_map' edge.symm.toEmbedding)
  rw [← eq] at ht hmin hbound
  refine ⟨U,trees.mpr ht,?_,?_⟩
  · intro V hv
    rw [← lengths,← lengths V]
    exact hmin _ (trees.mp hv)
  · intro F hf
    rw [← lengths,← lengths F]
    exact hbound _ (spanning.mp hf)

end GilbertPollakAudit
end
end
