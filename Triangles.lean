import Branches
import ThreePoint

/-!
The Euclidean Steiner ratio for at most three distinct terminals, including
sharpness. The lower bound compares with every finite connected competitor.
No existence theorem for a minimizing Steiner tree is used.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

theorem mst_pair_le (a b : ℂ) : mst {a,b} ≤ dist a b := by
  have hj : Joins {a,b} {(a,b)} := by
    apply joins_at.mpr
    intro c hc x hx
    rw [mem_singleton.mp hx]
    exact (hc (a,b) (mem_singleton_self _)).symm
  have hs : ({(a,b)} : Graph) ⊆ ({a,b} : Finset ℂ) ×ˢ {a,b} := by simp
  simpa [len] using mst_le hs hj

theorem mst_triple_le (a b c : ℂ) : mst {a,b,c} ≤ dist a b + dist a c := by
  have h := mst_union (P := {a,b}) (Q := {a,c}) (a := a) (by simp) (by simp)
  have he : ({a,b} ∪ {a,c} : Finset ℂ) = {a,b,c} := by
    ext
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [he] at h
  exact h.trans (add_le_add (mst_pair_le _ _) (mst_pair_le _ _))

private theorem longest_side_bound (a b c o : ℂ)
    (hab : dist a b ≤ dist b c) (hac : dist a c ≤ dist b c) :
    rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c :=
  (mul_le_mul_of_nonneg_left (mst_triple_le a b c) rho_pos.le).trans
    (three_point a b c o hab hac)

/-- Take a longest side in any of the three positions. -/
theorem mst_tripod_bound (a b c o : ℂ) :
    rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
  have h₁ (h : dist a b ≤ dist a c) (k : dist b c ≤ dist a c) :
      rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
    have h' := longest_side_bound b a c o (by rw [dist_comm b a]; exact h) k
    have he : ({b,a,c} : Finset ℂ) = {a,b,c} := by ext; simp [or_left_comm]
    rw [he] at h'
    linarith only [h']
  have h₂ (h : dist a c ≤ dist a b) (k : dist b c ≤ dist a b) :
      rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
    have h' := longest_side_bound c a b o (by rw [dist_comm c a]; exact h)
      (by rw [dist_comm c b]; exact k)
    have he : ({c,a,b} : Finset ℂ) = {a,b,c} := by
      ext
      simp [or_left_comm, or_comm]
    rw [he] at h'
    linarith only [h']
  rcases le_total (dist a b) (dist a c) with h | h
  · rcases le_total (dist a c) (dist b c) with k | k
    · exact longest_side_bound _ _ _ _ (h.trans k) k
    · exact h₁ h k
  · rcases le_total (dist a b) (dist b c) with k | k
    · exact longest_side_bound _ _ _ _ k (h.trans k)
    · exact h₂ h k

private theorem one_tip {a : ℂ} {P : Finset ℂ} {l : ℝ}
    (t : Branch a P l) (h : P.card ≤ 1) :
    ∃ b, P = {b} ∧ l = dist a b := by
  cases t with
  | tip a b => exact ⟨b, rfl, rfl⟩
  | fork _ _ u v hd =>
    rw [card_union_of_disjoint hd] at h
    have hu := card_pos.mpr u.nonempty
    have hv := card_pos.mpr v.nonempty
    omega

private theorem two_tips_bound {a : ℂ} {P : Finset ℂ} {l : ℝ}
    (t : Branch a P l) (h : P.card ≤ 2) : rho * mst (insert a P) ≤ l := by
  cases t with
  | tip a b =>
    exact (mul_le_of_le_one_left (mst_nonneg _) rho_le).trans (mst_pair_le a b)
  | fork a o u v hd =>
    rw [card_union_of_disjoint hd] at h
    have hu := card_pos.mpr u.nonempty
    have hv := card_pos.mpr v.nonempty
    obtain ⟨b,hb,hl⟩ := one_tip u (by omega)
    obtain ⟨c,hc,hr⟩ := one_tip v (by omega)
    rw [hb,hc,hl,hr,singleton_union,dist_comm a o]
    exact mst_tripod_bound a b c o

/-- Gilbert–Pollak for up to three terminals in the ordinary Euclidean plane. -/
theorem steiner_ratio_card_le_three (P : Finset ℂ) (h : P.card ≤ 3) :
    rho * mst P ≤ steiner P := by
  by_cases hn : P.card ≤ 1
  · rw [small_mst hn, mul_zero]
    exact steiner_nonneg P
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  have he : (P.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have ht : (P.erase a).card ≤ 2 := by rw [card_erase_of_mem ha]; omega
  have H := (branch_bound (a := a) he (rho * mst (insert a (P.erase a)))).2
    (fun _ t => two_tips_bound t ht)
  rwa [insert_erase ha] at H

/-- Given any one edge, a terminal outside its endpoints must be reached by
some other edge. Loops may be present but cannot cross the singleton cut. -/
private theorem another_edge {P : Finset ℂ} {F : Graph}
    (hp : P.card = 3) (hj : Joins P F) (e : ℂ × ℂ) :
    ∃ f ∈ F, f.1 ≠ f.2 ∧ f ≠ e := by
  have outside (Q : Finset ℂ) (hq : Q.card ≤ 2) : ∃ x ∈ P, x ∉ Q := by
    by_contra! h
    have hc := card_le_card (show P ⊆ Q from fun {x} hx => h x hx)
    omega
  obtain ⟨x,hx,hxe⟩ := outside {e.1,e.2} (by
    have h := card_insert_le e.1 ({e.2} : Finset ℂ)
    rw [card_singleton] at h
    exact h)
  obtain ⟨y,hy,hyx⟩ := outside {x} (by simp)
  simp only [mem_insert, mem_singleton, not_or] at hxe hyx
  by_contra! h
  let c (z : ℂ) : ℤ := if z = x then 1 else 0
  have hc (f) (hf : f ∈ F) : c f.1 = c f.2 := by
    by_cases hn : f.1 = f.2
    · rw [hn]
    rw [h f hf hn]
    simp [c,Ne.symm hxe.1,Ne.symm hxe.2]
  have bad := hj c hc y hy x hx
  simp [c,hyx] at bad

theorem unit_triangle_mst (a b c : ℂ) (hab : dist a b = 1)
    (hac : dist a c = 1) (hbc : dist b c = 1) :
    ({a,b,c} : Finset ℂ).card = 3 ∧ mst {a,b,c} = 2 := by
  have ha : a ≠ b := dist_pos.mp (by rw [hab]; norm_num)
  have hb : a ≠ c := dist_pos.mp (by rw [hac]; norm_num)
  have hc : b ≠ c := dist_pos.mp (by rw [hbc]; norm_num)
  have hp : ({a,b,c} : Finset ℂ).card = 3 := by
    rw [card_insert_of_notMem (by simp [ha,hb]),
      card_insert_of_notMem (by simp [hc]), card_singleton]
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · have h := mst_triple_le a b c
    rw [hab,hac] at h
    linarith only [h]
  obtain ⟨F,hs,hj,hlen⟩ := mst_attained {a,b,c}
  have hu (e : ℂ × ℂ) (he : e ∈ F) (hne : e.1 ≠ e.2) : dist e.1 e.2 = 1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hs he)
    simp only [mem_insert, mem_singleton] at hx hy
    have hba := (dist_comm b a).trans hab
    have hca := (dist_comm c a).trans hac
    have hcb := (dist_comm c b).trans hbc
    grind
  obtain ⟨e,he,hne,_⟩ := another_edge hp hj (0,0)
  obtain ⟨f,hf,hnf,hfe⟩ := another_edge hp hj e
  calc
    (2 : ℝ) = len {f,e} := by
      rw [len, sum_insert (by simpa using hfe), sum_singleton, hu f hf hnf, hu e he hne]
      norm_num
    _ ≤ len F := len_mono (insert_subset hf (singleton_subset_iff.mpr he))
    _ = _ := hlen

/-- The unit equilateral triangle with base from 0 to 1 attains the ratio.
The branch through its center gives the matching upper bound. -/
theorem three_point_sharp :
    ∃ P : Finset ℂ, P.card = 3 ∧ mst P = 2 ∧ steiner P = Real.sqrt 3 := by
  let a : ℂ := ⟨0,0⟩
  let b : ℂ := ⟨1,0⟩
  let c : ℂ := ⟨1/2,Real.sqrt 3 / 2⟩
  let o : ℂ := ⟨1/2,Real.sqrt 3 / 6⟩
  have hd : dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧
      dist a o = Real.sqrt 3 / 3 ∧ dist o b = Real.sqrt 3 / 3 ∧
      dist o c = Real.sqrt 3 / 3 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      dsimp only [a,b,c,o]
      linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨hab,hac,hbc,hao,hob,hoc⟩ := hd
  obtain ⟨hcard,hm⟩ := unit_triangle_mst a b c hab hac hbc
  have hne : b ≠ c := dist_pos.mp (by rw [hbc]; norm_num)
  have ht := (Branch.fork a o (.tip o b) (.tip o c) (by simp [hne])).ge_steiner
  rw [singleton_union, hao, hob, hoc] at ht
  have hl := steiner_ratio_card_le_three {a,b,c} hcard.le
  rw [hm, rho] at hl
  exact ⟨_,hcard,hm,le_antisymm (by linarith only [ht]) (by linarith only [hl])⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.steiner_ratio_card_le_three
#print axioms GilbertPollak.Plane.three_point_sharp
