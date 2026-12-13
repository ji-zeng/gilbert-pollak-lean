import Inequality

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
#print axioms GilbertPollak.Plane.joins_iff_spans
#print axioms GilbertPollak.Plane.minimum_tree
#print axioms GilbertPollak.Plane.network_comparison
#print axioms GilbertPollak.Plane.gilbert_pollak_explicit
