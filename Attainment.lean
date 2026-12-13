import Branches
import Mathlib.Topology.Order.Compact

/-!
Existence of a minimizing branch in the Euclidean plane.

Moving an anchor increases the infimum by at most the distance moved.
Thus each split has a continuous cost as a function of its first junction.
The cost dominates the distance to the anchor, so a compact ball suffices
to find the minimum. The finite choice of a split and induction on strict
subsets then give an actual branch attaining the infimum.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- Add the segment from the new anchor to the old one. -/
theorem steiner_insert_le (a b : ℂ) (P : Finset ℂ) :
    steiner (insert a P) ≤ dist a b + steiner (insert b P) := by
  suffices steiner (insert a P) - dist a b ≤ steiner (insert b P) by linarith
  apply le_csInf (costs_nonempty _)
  rintro _ ⟨F, hj, rfl⟩
  have hg : Joins (insert a P) ({(a,b)} ∪ F) := by
    apply joins_at.mpr
    intro c hc x hx
    have hab : c a = c b := hc (a,b) (mem_union_left _ (mem_singleton_self _))
    exact (joins_at.mp hj c (fun e he => hc e (mem_union_right _ he)) x hx).trans hab.symm
  have h := (steiner_le hg).trans (len_union _ _)
  rw [show len {(a,b)} = dist a b by simp [len]] at h
  linarith

theorem lipschitz_steiner_insert (P : Finset ℂ) :
    LipschitzWith 1 (fun a : ℂ => steiner (insert a P)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := steiner_insert_le b a P
  rw [dist_comm b a] at h
  exact abs_le.mpr ⟨by linarith, by linarith [steiner_insert_le a b P]⟩

private abbrev Parts := Finset ℂ × Finset ℂ

private def splits (P : Finset ℂ) : Finset Parts :=
  (P.powerset ×ˢ P.powerset).filter fun D =>
    D.1.Nonempty ∧ D.2.Nonempty ∧ Disjoint D.1 D.2 ∧ D.1 ∪ D.2 = P

private def forkCost (a : ℂ) (D : Parts) (x : ℂ) : ℝ :=
  dist a x + steiner (insert x D.1) + steiner (insert x D.2)

private theorem fork_min (a : ℂ) (D : Parts) :
    ∃ x, ∀ y, forkCost a D x ≤ forkCost a D y := by
  let f := forkCost a D
  have hf : Continuous f :=
    ((continuous_const.dist continuous_id).add (lipschitz_steiner_insert D.1).continuous).add
      (lipschitz_steiner_insert D.2).continuous
  have bound (y : ℂ) : dist a y ≤ f y :=
    (le_add_of_nonneg_right (steiner_nonneg _)).trans (le_add_of_nonneg_right (steiner_nonneg _))
  have ha : a ∈ Metric.closedBall a (f a) := Metric.mem_closedBall'.mpr (bound a)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a, ha⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : dist a y ≤ f a
  · exact hx (Metric.mem_closedBall'.mpr hy)
  · exact (hx ha).trans ((le_of_not_ge hy).trans (bound y))

private theorem classify {a : ℂ} {P : Finset ℂ} {l : ℝ} (t : Branch a P l) :
    (∃ x, P = {x} ∧ l = dist a x) ∨ ∃ D ∈ splits P, ∃ x, forkCost a D x ≤ l := by
  cases t with
  | tip a b => exact Or.inl ⟨b, rfl, rfl⟩
  | @fork U V l r a b tl tr hd =>
    right
    refine ⟨(U,V), mem_filter.mpr ⟨?_, tl.nonempty, tr.nonempty, hd, rfl⟩, b, ?_⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,
        mem_powerset.mpr subset_union_right⟩
    · exact add_le_add (add_le_add le_rfl tl.ge_steiner) tr.ge_steiner

private theorem of_min {a : ℂ} {P : Finset ℂ} {l : ℝ} (t : Branch a P l)
    (h : ∀ r, Branch a P r → l ≤ r) : Branch a P (steiner (insert a P)) := by
  rw [le_antisymm t.ge_steiner ((branch_bound t.nonempty l).mpr h)]
  exact t

/-- A minimum exists also when the anchor is itself one of the leaves.
Zero-length segments are allowed by the branch constructors. -/
theorem attained_branch (a : ℂ) (P : Finset ℂ) (hp : P.Nonempty) :
    Branch a P (steiner (insert a P)) := by
  induction P using Finset.strongInductionOn generalizing a with
  | _ P ih =>
    by_cases hs : (splits P).Nonempty
    case neg =>
      obtain ⟨l, t, _⟩ := branch_of_graph (complete_joins (insert a P)) hp
      have tip {r : ℝ} (u : Branch a P r) : ∃ b, P = {b} ∧ r = dist a b := by
        rcases classify u with h | ⟨D, hd, _⟩
        · exact h
        · exact (hs ⟨D, hd⟩).elim
      apply of_min t
      intro r u
      obtain ⟨b, hb, hl⟩ := tip t
      obtain ⟨c, hc, hr⟩ := tip u
      rw [hl, hr, singleton_inj.mp (hb.symm.trans hc)]
    let root (D : Parts) := Classical.choose (fork_min a D)
    have root_min (D : Parts) (x : ℂ) : forkCost a D (root D) ≤ forkCost a D x :=
      Classical.choose_spec (fork_min a D) x
    obtain ⟨D, hD, hbest⟩ := exists_min_image (splits P) (fun E => forkCost a E (root E)) hs
    obtain ⟨hu, hv, hd, he⟩ := (mem_filter.mp hD).2
    have lu : D.1 ⊂ P := by
      rw [← he]
      refine ⟨subset_union_left, fun h => ?_⟩
      obtain ⟨x, hx⟩ := hv
      exact disjoint_left.mp hd (h (mem_union_right _ hx)) hx
    have lv : D.2 ⊂ P := by
      rw [← he]
      refine ⟨subset_union_right, fun h => ?_⟩
      obtain ⟨x, hx⟩ := hu
      exact disjoint_left.mp hd hx (h (mem_union_left _ hx))
    have t : Branch a P (forkCost a D (root D)) := by
      rw [← he]
      exact .fork a (root D) (ih _ lu _ hu) (ih _ lv _ hv) hd
    apply of_min t
    intro r u
    rcases classify u with ⟨b, hb, _⟩ | ⟨E, hE, x, hx⟩
    · have h₁ := card_pos.mpr hu
      have h₂ := card_lt_card lu
      rw [hb, card_singleton] at h₂
      omega
    · exact (hbest E hE).trans ((root_min E x).trans hx)

/-- The infimum over all finite connected segment networks is a minimum. -/
theorem steiner_attained (P : Finset ℂ) :
    ∃ F : Graph, Joins P F ∧ len F = steiner P := by
  by_cases hp : P.Nonempty
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨F, hj, hl⟩ := (attained_branch a P ⟨a, ha⟩).graph
    rw [insert_eq_of_mem ha] at hj hl
    exact ⟨F, hj, le_antisymm hl (steiner_le hj)⟩
  · rw [not_nonempty_iff_eq_empty.mp hp]
    have h : Joins ∅ ∅ := by intro c hc x hx; simp at hx
    exact ⟨∅, h, le_antisymm (by simpa [len] using steiner_nonneg ∅) (steiner_le h)⟩

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.lipschitz_steiner_insert
#print axioms GilbertPollak.Plane.attained_branch
#print axioms GilbertPollak.Plane.steiner_attained
