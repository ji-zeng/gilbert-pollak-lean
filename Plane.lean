import Certificate
import Mathlib.Analysis.Complex.Basic

/-!
The geometric problem in the ordinary Euclidean plane ℂ.
A graph is a finite collection of pairs, read as undirected segments.
Opposite orientations can both occur. Each occurrence pays its own length.
Connectivity asks that every integer coloring constant on the edges is
constant on the terminals. This is equivalent to joining them by paths.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
abbrev Graph := Finset (ℂ × ℂ)

def Joins (P : Finset ℂ) (F : Graph) : Prop :=
  ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) →
    ∀ x ∈ P, ∀ y ∈ P, c x = c y

def len (F : Graph) : ℝ := ∑ e ∈ F, dist e.1 e.2

def costs (P : Finset ℂ) : Set ℝ :=
  {l | ∃ F : Graph, Joins P F ∧ l = len F}

def terminalCosts (P : Finset ℂ) : Set ℝ :=
  {l | ∃ F : Graph, F ⊆ P ×ˢ P ∧ Joins P F ∧ l = len F}

def steiner (P : Finset ℂ) : ℝ := sInf (costs P)
def mst (P : Finset ℂ) : ℝ := sInf (terminalCosts P)
def rho : ℝ := Real.sqrt 3 / 2
def Conjecture : Prop := ∀ P : Finset ℂ, rho * mst P ≤ steiner P

variable {P Q : Finset ℂ} {F H : Graph}

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem rho_le : rho ≤ 1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem len_nonneg (F : Graph) : 0 ≤ len F :=
  sum_nonneg fun _ _ => dist_nonneg

theorem len_mono (h : F ⊆ H) : len F ≤ len H :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => dist_nonneg)

theorem len_union (F H : Graph) : len (F ∪ H) ≤ len F + len H := by
  have ha : len (F ∪ H) + len (F ∩ H) = len F + len H :=
    by unfold len; exact sum_union_inter
  exact (le_add_of_nonneg_right (len_nonneg _)).trans_eq ha

theorem complete_joins (P : Finset ℂ) : Joins P (P ×ˢ P) := by
  intro c hc x hx y hy
  exact hc (x,y) (mem_product.mpr ⟨hx,hy⟩)

theorem costs_nonempty (P : Finset ℂ) : (costs P).Nonempty :=
  ⟨_, _, complete_joins P, rfl⟩

theorem costs_bdd (P : Finset ℂ) : BddBelow (costs P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, _, rfl⟩
  exact len_nonneg F

theorem terminal_bdd (P : Finset ℂ) : BddBelow (terminalCosts P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, _, _, rfl⟩
  exact len_nonneg F

theorem steiner_le (h : Joins P F) : steiner P ≤ len F :=
  csInf_le (costs_bdd P) ⟨F, h, rfl⟩

theorem mst_le (hs : F ⊆ P ×ˢ P) (h : Joins P F) : mst P ≤ len F :=
  csInf_le (terminal_bdd P) ⟨F, hs, h, rfl⟩

theorem steiner_nonneg (P : Finset ℂ) : 0 ≤ steiner P := by
  apply le_csInf (costs_nonempty P)
  rintro _ ⟨F, _, rfl⟩
  exact len_nonneg F

theorem mst_attained (P : Finset ℂ) :
    ∃ F : Graph, F ⊆ P ×ˢ P ∧ Joins P F ∧ len F = mst P := by
  let choices := (P ×ˢ P).powerset.filter (Joins P)
  have nonempty : choices.Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), complete_joins P⟩⟩
  obtain ⟨F, hf, hmin⟩ := exists_min_image choices len nonempty
  obtain ⟨hf',hj⟩ := mem_filter.mp hf
  have hs := mem_powerset.mp hf'
  refine ⟨F, hs, hj, le_antisymm ?_ (mst_le hs hj)⟩
  apply le_csInf (show (terminalCosts P).Nonempty from ⟨_, F, hs, hj, rfl⟩)
  rintro _ ⟨G, hg, hgj, rfl⟩
  exact hmin G (mem_filter.mpr ⟨mem_powerset.mpr hg,hgj⟩)

theorem steiner_le_mst (P : Finset ℂ) : steiner P ≤ mst P := by
  obtain ⟨_, _, hj, hlen⟩ := mst_attained P
  exact (steiner_le hj).trans_eq hlen

theorem mst_nonneg (P : Finset ℂ) : 0 ≤ mst P :=
  (steiner_nonneg P).trans (steiner_le_mst P)

theorem mst_union {a : ℂ} (ha : a ∈ P) (ha' : a ∈ Q) :
    mst (P ∪ Q) ≤ mst P + mst Q := by
  obtain ⟨F, hf, hj, he⟩ := mst_attained P
  obtain ⟨G, hg, hk, he'⟩ := mst_attained Q
  rw [← he, ← he']
  refine le_trans (mst_le (F := F ∪ G) ?_ ?_) (len_union F G)
  · intro e h
    rcases mem_union.mp h with h | h
    · obtain ⟨a,b⟩ := mem_product.mp (hf h)
      exact mem_product.mpr ⟨mem_union_left _ a, mem_union_left _ b⟩
    · obtain ⟨a,b⟩ := mem_product.mp (hg h)
      exact mem_product.mpr ⟨mem_union_right _ a, mem_union_right _ b⟩
  · intro c hc x hx y hy
    have same (w : ℂ) (hw : w ∈ P ∪ Q) : c w = c a := by
      rcases mem_union.mp hw with h | h
      · exact hj c (fun e he => hc e (mem_union_left _ he)) _ h _ ha
      · exact hk c (fun e he => hc e (mem_union_right _ he)) _ h _ ha'
    exact (same x hx).trans (same y hy).symm

theorem conjecture_iff : Conjecture ↔
    ∀ (P : Finset ℂ) (F : Graph), Joins P F → rho * mst P ≤ len F := by
  constructor
  · exact fun h P _ hj => (h P).trans (steiner_le hj)
  · intro h P
    apply le_csInf (costs_nonempty P)
    rintro _ ⟨F, hj, rfl⟩
    exact h P F hj

theorem len_image_le {I : Type*} (s : Finset I) (f : I → ℂ × ℂ) :
    len (s.image f) ≤ ∑ e ∈ s, dist (f e).1 (f e).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len]
  | @insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left dist_nonneg)
    · unfold len at *
      rw [sum_insert h]
      exact add_le_add_right ih _

/-- All boundary marks have terminal positions. Only original marks
must be connected before equal positions are identified. -/
structure Realization {V A I : Type*} {n : ℕ} (G : Network V A I n)
    (P : Finset ℂ) where
  p : A → ℂ
  mem : ∀ a, p a ∈ P
  covers : ∀ x ∈ P, ∃ i ≤ n, p (G.original i) = x
  length : ∀ e ∈ G.edges, G.length e = dist (p (G.source e)) (p (G.target e))

theorem Realization.lower {V A I : Type*} {n : ℕ} {G : Network V A I n}
    (R : Realization G P) : G.CostLowerBound (mst P) := by
  classical
  intro h binary con
  let f (e : I) := (R.p (G.source e), R.p (G.target e))
  let J := G.edges.filter fun e => h e ≠ 0
  have hs : J.image f ⊆ P ×ˢ P := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨R.mem _, R.mem _⟩
  have hj : Joins P (J.image f) := by
    intro c hc x hx y hy
    have he (e) (ha : e ∈ G.edges) (hb : h e ≠ 0) :
        (c ∘ R.p) (G.source e) = (c ∘ R.p) (G.target e) :=
      hc (f e) (mem_image_of_mem f (mem_filter.mpr ⟨ha,hb⟩))
    obtain ⟨i,hi,rfl⟩ := R.covers x hx
    obtain ⟨j,hj,rfl⟩ := R.covers y hy
    exact (con _ he i hi).trans (con _ he j hj).symm
  refine (mst_le hs hj).trans ((len_image_le J f).trans ?_)
  unfold J
  rw [Finset.sum_filter]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro e he
  rcases binary e he with h0 | h1
  · simp [h0]
  · simp [h1, f, R.length e he]

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.conjecture_iff
#print axioms GilbertPollak.Plane.mst_attained
#print axioms GilbertPollak.Plane.Realization.lower
