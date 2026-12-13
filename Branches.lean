import Plane

/-!
A branch starts at an anchor and reaches a nonempty finite set of leaves.
A split pays for one shared segment, then two subbranches. Zero lengths
are allowed. These statements require neither general position nor the
existence of a minimizing Steiner tree.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

inductive Branch : ℂ → Finset ℂ → ℝ → Prop
  | tip (a b : ℂ) : Branch a {b} (dist a b)
  | fork {P Q : Finset ℂ} {l r : ℝ} (a b : ℂ)
      (left : Branch b P l) (right : Branch b Q r)
      (apart : Disjoint P Q) : Branch a (P ∪ Q) (dist a b + l + r)

variable {a b : ℂ} {P Q : Finset ℂ} {l r : ℝ} {F : Graph}

theorem Branch.nonempty (t : Branch a P l) : P.Nonempty := by
  induction t with
  | tip => exact singleton_nonempty _
  | fork _ _ _ _ _ ih _ => exact ih.mono subset_union_left

theorem Branch.extend (a : ℂ) (t : Branch b P l) :
    ∃ r, Branch a P r ∧ r ≤ dist a b + l := by
  cases t with
  | tip x y => exact ⟨_, .tip _ _, dist_triangle _ _ _⟩
  | fork x y tl tr h =>
    exact ⟨_, .fork a y tl tr h, by linarith [dist_triangle a b y]⟩

theorem joins_at : Joins (insert a P) F ↔
    ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) → ∀ x ∈ P, c x = c a := by
  constructor
  · intro j c hc x hx
    exact j c hc x (mem_insert_of_mem hx) a (mem_insert_self _ _)
  · intro h c hc x hx y hy
    have H (w : ℂ) (hw : w ∈ insert a P) : c w = c a := by
      rcases mem_insert.mp hw with rfl | hw
      · rfl
      · exact h c hc _ hw
    exact (H x hx).trans (H y hy).symm

theorem Branch.graph (t : Branch a P l) :
    ∃ F, Joins (insert a P) F ∧ len F ≤ l := by
  induction t with
  | tip x y =>
    refine ⟨{(x,y)}, joins_at.mpr ?_, by simp [len]⟩
    intro c hc w hw
    have hw' := mem_singleton.mp hw
    subst w
    exact (hc (x,y) (mem_singleton_self _)).symm
  | fork x y tl tr h ih il =>
    obtain ⟨F,hF,leF⟩ := ih
    obtain ⟨G,hG,leG⟩ := il
    refine ⟨{(x,y)} ∪ (F ∪ G), joins_at.mpr ?_, ?_⟩
    · intro c hc w hw
      have hy : c y = c x := (hc (x,y) (mem_union_left _ (mem_singleton_self _))).symm
      refine Eq.trans ?_ hy
      rcases mem_union.mp hw with hw|hw
      · exact joins_at.mp hF c (fun e he => hc e (mem_union_right _ (mem_union_left _ he))) w hw
      · exact joins_at.mp hG c (fun e he => hc e (mem_union_right _ (mem_union_right _ he))) w hw
    · apply (len_union _ _).trans
      rw [show len {(x,y)} = dist x y by simp [len]]
      linarith [len_union F G]

private theorem first_edge (hj : Joins (insert a P) F) (hp : ∃ x ∈ P, x ≠ a) :
    ∃ e ∈ F, ∃ b, b ≠ a ∧ (e = (a,b) ∨ e = (b,a)) := by
  by_contra! h
  let c (x : ℂ) : ℤ := if x = a then 0 else 1
  have hc : ∀ e ∈ F, c e.1 = c e.2 := by
    rintro ⟨x,y⟩ he
    by_cases h₁ : x = a
    · subst x
      by_cases h₂ : y = a
      · simp [c,h₂]
      · exact (h _ he y h₂ |>.1 rfl).elim
    · by_cases h₂ : y = a
      · subst y
        exact (h _ he x h₁ |>.2 rfl).elim
      · simp [c,h₁,h₂]
  obtain ⟨x,hx,hxa⟩ := hp
  have hbad := joins_at.mp hj c hc x hx
  simp [c,hxa] at hbad

/-- Splitting at one edge. Distance is paid just once, even though the
anchor b can itself be one of the leaves. -/
private theorem divide (h : ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) →
    c a = c b → ∀ x ∈ P, c x = c a) (hn : ¬ Joins (insert a P) F) :
    ∃ U V : Finset ℂ, ∃ K L : Graph, Disjoint U V ∧ U ∪ V = P ∧ V.Nonempty ∧
      K ⊆ F ∧ L ⊆ F ∧ len K + len L = len F ∧
      Joins (insert a U) K ∧ Joins (insert b V) L := by
  rw [joins_at] at hn
  push Not at hn
  obtain ⟨z,hz,w,hw,hwz⟩ := hn
  have hb : z b ≠ z a := fun e => hwz (h z hz e.symm w hw)
  let U := P.filter fun x => z x = z a
  let V := P.filter fun x => z x ≠ z a
  let K := F.filter fun e => z e.1 = z a
  let L := F.filter fun e => z e.1 ≠ z a
  refine ⟨U, V, K, L, ?_, ?_, ⟨w,mem_filter.mpr ⟨hw,hwz⟩⟩, filter_subset _ _,
    filter_subset _ _, ?_, joins_at.mpr ?_, joins_at.mpr ?_⟩
  · exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · exact filter_union_filter_not_eq _ _
  · unfold len K L
    exact sum_filter_add_sum_filter_not _ _ _
  · intro c hc x hx
    obtain ⟨hx, hxz⟩ := mem_filter.mp hx
    let d (y : ℂ) := if z y = z a then c y else c a
    have hd (e) (he : e ∈ F) : d e.1 = d e.2 := by
      by_cases he' : z e.1 = z a
      · have hv := hc e (mem_filter.mpr ⟨he, he'⟩)
        simp [d, ← hz e he, he', hv]
      · simp [d, ← hz e he, he']
    simpa [d,hxz] using h d hd (by simp [d,hb]) _ hx
  · intro c hc x hx
    obtain ⟨hx, hxz⟩ := mem_filter.mp hx
    let d (y : ℂ) := if z y = z a then c b else c y
    have hd (e) (he : e ∈ F) : d e.1 = d e.2 := by
      by_cases he' : z e.1 = z a
      · simp [d, ← hz e he, he']
      · have hv := hc e (mem_filter.mpr ⟨he, he'⟩)
        simp [d, ← hz e he, he', hv]
    simpa [d,hxz] using h d hd (by simp [d]) _ hx

/-- Turn any connected competitor into a rooted binary tree of no greater
length. This includes graphs with cycles, duplicates, or unused edges. -/
theorem branch_of_graph (hj : Joins (insert a P) F) (hp : P.Nonempty) :
    ∃ l, Branch a P l ∧ l ≤ len F := by
  induction F using Finset.strongInductionOn generalizing a P with
  | _ F ih =>
    by_cases h : ∃ x ∈ P, x ≠ a
    case neg =>
      push Not at h
      have ha : a ∈ P := by obtain ⟨x,hx⟩ := hp; exact h x hx ▸ hx
      have eq : P = {a} := by
        ext x
        rw [mem_singleton]
        exact ⟨h x, fun he => he.symm ▸ ha⟩
      subst P
      exact ⟨_, .tip _ _, by rw [dist_self]; exact len_nonneg _⟩
    obtain ⟨e,he,b,_,hab⟩ := first_edge hj h
    let H := F.erase e
    have hs : H ⊂ F := erase_ssubset he
    have ht : len F = dist a b + len H := by
      have m := add_sum_erase F (fun e => dist e.1 e.2) he
      have d : dist e.1 e.2 = dist a b := by rcases hab with rfl|rfl; rfl; exact dist_comm _ _
      rw [d] at m
      exact m.symm
    by_cases hk : Joins (insert a P) H
    · obtain ⟨l,t,hl⟩ := ih H hs hk hp
      exact ⟨l,t,hl.trans (len_mono hs.1)⟩
    have bridge (c : ℂ → ℤ) (hc : ∀ e ∈ H, c e.1 = c e.2) (hc' : c a = c b) :
        ∀ x ∈ P, c x = c a := by
      apply joins_at.mp hj c
      intro f hf
      by_cases hfe : f = e
      · rw [hfe]
        rcases hab with rfl|rfl
        · exact hc'
        · exact hc'.symm
      · exact hc _ (mem_erase.mpr ⟨hfe,hf⟩)
    obtain ⟨U,V,K,L,hdis,hunion,hv,hk,hl,hcost,hU,hV⟩ := divide bridge hk
    obtain ⟨r,tr,lr⟩ := ih L (Finset.ssubset_of_subset_of_ssubset hl hs) hV hv
    rw [← hunion]
    by_cases hu : U.Nonempty
    · obtain ⟨l,tl,ll⟩ := ih K (Finset.ssubset_of_subset_of_ssubset hk hs) hU hu
      obtain ⟨s,ts,ls⟩ := tr.extend a
      exact ⟨_,.fork a a tl ts hdis,by rw [dist_self]; linarith⟩
    · rw [not_nonempty_iff_eq_empty.mp hu, empty_union]
      obtain ⟨s,ts,ls⟩ := tr.extend a
      exact ⟨_,ts,by linarith [len_nonneg K]⟩

theorem Branch.ge_steiner (t : Branch a P l) : steiner (insert a P) ≤ l := by
  obtain ⟨_, hj, hl⟩ := t.graph
  exact (steiner_le hj).trans hl

theorem branch_bound (hp : P.Nonempty) (x : ℝ) :
    x ≤ steiner (insert a P) ↔ ∀ l, Branch a P l → x ≤ l := by
  constructor
  · exact fun h _ t => h.trans t.ge_steiner
  · intro h
    apply le_csInf (costs_nonempty _)
    rintro _ ⟨F, hj, rfl⟩
    obtain ⟨l,ht,hl⟩ := branch_of_graph hj hp
    exact (h _ ht).trans hl

theorem small_mst {P : Finset ℂ} (h : P.card ≤ 1) : mst P = 0 := by
  refine le_antisymm ?_ (mst_nonneg P)
  have hj : Joins P ∅ := by
    intro c _ x hx y hy
    exact congrArg c (card_le_one.mp h x hx y hy)
  simpa [len] using mst_le (empty_subset _) hj

theorem all_branches_iff : Conjecture ↔
    ∀ a P l, a ∉ P → Branch a P l → rho * mst (insert a P) ≤ l := by
  constructor
  · exact fun h a P l _ t => (h _).trans t.ge_steiner
  · intro h P
    by_cases hn : P.card ≤ 1
    · rw [small_mst hn,mul_zero]
      exact steiner_nonneg P
    have hh : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := hh
    have he : (P.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have H := (branch_bound (a := a) he (rho * mst (insert a (P.erase a)))).2
      (fun l t => h a _ l (notMem_erase _ _) t)
    rwa [insert_erase ha] at H

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.branch_of_graph
#print axioms GilbertPollak.Plane.all_branches_iff
