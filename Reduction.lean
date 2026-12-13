import Arms
import Attainment

/-!
Reduction to full equilibrated trees. Terminal splits are handled by
strong induction on the terminal set. At a junction all three components
are retained, so a zero edge between two junctions would expose four
unit directions with pairwise angle at least 120 degrees.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b c o : ℂ} {A B C T : Finset ℂ} {l m n : ℝ}

def Indecomposable (T : Finset ℂ) : Prop :=
  ∀ (U V : Finset ℂ) (z : ℂ), U ⊂ T → V ⊂ T → U ∪ V = T →
    z ∈ U → z ∈ V → steiner T < steiner U + steiner V

private theorem unsplit_aux (h : Indecomposable T) (u : A ∪ B ∪ C = T)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (b0 : B.Nonempty) (c0 : C.Nonempty)
    (p : Link o A l) (q : Link o B m) (r : Link o C n)
    (cost : l + m + n ≤ steiner T) (ho : o ∈ A) : False := by
  obtain ⟨x,hx⟩ := b0
  obtain ⟨y,hy⟩ := c0
  subst T
  have G : A ∪ C ⊂ A ∪ B ∪ C := by
    refine ⟨?_,fun H => ?_⟩
    · intro w hw
      simp only [mem_union] at *
      tauto
    · have h' := mem_union.mp (H (mem_union_left C (mem_union_right A hx)))
      exact h'.elim (fun ha => disjoint_left.mp ab ha hx) (disjoint_left.mp bc hx)
  have K : insert o B ⊂ A ∪ B ∪ C := by
    refine ⟨?_,fun H => ?_⟩
    · intro w hw
      simp only [mem_union,mem_insert] at *
      rcases hw with rfl|hw
      · exact Or.inl (Or.inl ho)
      · exact Or.inl (Or.inr hw)
    · have hy' := mem_insert.mp (H (mem_union_right (A ∪ B) hy))
      rcases hy' with h' | h'
      · subst y
        exact disjoint_left.mp ac ho hy
      · exact disjoint_left.mp bc h' hy
  have eq : A ∪ C ∪ insert o B = A ∪ B ∪ C := by
    ext w
    simp only [mem_union,mem_insert]
    by_cases hw : w = o
    · simp [hw,ho]
    · tauto
  have bad := h _ _ o G K eq (mem_union_left _ ho) (mem_insert_self _ _)
  linarith [(p.add r).lower,q.ins]

private theorem unsplit (h : Indecomposable T) (u : A ∪ B ∪ C = T)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (a0 : A.Nonempty) (b0 : B.Nonempty) (c0 : C.Nonempty)
    (p : Link o A l) (q : Link o B m) (r : Link o C n)
    (cost : l + m + n ≤ steiner T) : o ∉ T := by
  intro hmem
  rw [← u,mem_union,mem_union] at hmem
  rcases hmem with (ha|hb)|hc
  · exact unsplit_aux h u ab ac bc b0 c0 p q r cost ha
  · exact unsplit_aux h (by rw [← u]; ac_rfl) ab.symm bc ac a0 c0 q p r (by linarith) hb
  · exact unsplit_aux h (by rw [← u]; ac_rfl) ac.symm bc.symm ab a0 b0 r p q (by linarith) hc

/-- A complement at the root terminal, or two accessible outside arms
at a previously visited junction. -/
private def Outside (T : Finset ℂ) (o : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  o ∈ T ∨ ∃ B C m n b c, A = B ∪ C ∧ l = m+n ∧ Arm o b B m ∧ Arm o c C n

private theorem to_full (prime : Indecomposable T) (t : Branch a A l)
    (u : A ∪ C = T) (apart : Disjoint A C) (c0 : C.Nonempty)
    (avoid : a ∉ A) (rest : Link a C n) (out : Outside T a C n)
    (cost : l + n ≤ steiner T) : ∃ b, Full a b A l := by
  induction t generalizing C n with
  | tip a b => exact ⟨b, .tip (by simpa using avoid)⟩
  | @fork A B l m a b t s ab il ir =>
    obtain ⟨ac,bc⟩ := disjoint_union_left.mp apart
    have H : l + m + (dist b a + n) ≤ steiner T := by rw [dist_comm]; linarith
    have hn := unsplit prime u ab ac bc t.nonempty s.nonempty c0
      t.link s.link (rest.extend b) H
    have na : b ∉ A := fun he => hn (u ▸ mem_union_left _ (mem_union_left _ he))
    have nb : b ∉ B := fun he => hn (u ▸ mem_union_left _ (mem_union_right _ he))
    obtain ⟨x,hx⟩ := t.expose na
    obtain ⟨y,hy⟩ := s.expose nb
    have hne : a ≠ b := by
      intro he
      subst a
      rcases out with he | ⟨D,E,v,w,d,e,rfl,rfl,hd,he⟩
      · exact hn he
      · apply hx.no_four hy hd he
        rw [show A ∪ B ∪ D ∪ E = T by rw [union_assoc (A ∪ B) D E]; exact u]
        rw [dist_self] at cost
        linarith
    have h0 := Arm.make hne.symm rest
    have restL := hy.link.add h0.link
    have restR := hx.link.add h0.link
    obtain ⟨c,hc⟩ := il (C := B ∪ C) (n := m + (dist b a + n)) (by rw [← union_assoc]; exact u)
      (disjoint_union_right.mpr ⟨ab,ac⟩) (c0.mono subset_union_right)
      na restL (.inr ⟨_,_,_,_,_,_,rfl,rfl,hy,h0⟩) (by linarith)
    obtain ⟨d,hd⟩ := ir (C := A ∪ C) (n := l + (dist b a + n)) (by rw [← u]; ac_rfl)
      (disjoint_union_right.mpr ⟨ab.symm,bc⟩) (c0.mono subset_union_right)
      nb restR (.inr ⟨_,_,_,_,_,_,rfl,rfl,hx,h0⟩) (by linarith)
    refine ⟨_,.fork hne hc hd ab ?_⟩
    exact h0.balance hc.arm hd.arm (by rw [show C ∪ A ∪ B = T by rw [← u]; ac_rfl]; linarith)

/-- In an indecomposable terminal set one can choose any terminal as the
root. Every positive-length segment and every junction balance is explicit. -/
theorem full_minimum (prime : Indecomposable T) (ha : a ∈ T) (ht : 1 < T.card) :
    ∃ b, Full a b (T.erase a) (steiner T) := by
  have hp : (T.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have t := attained_branch a (T.erase a) hp
  rw [insert_erase ha] at t
  exact to_full prime t (C := {a}) (n := 0)
    (by rw [union_comm, singleton_union, insert_erase ha])
    (by simp) (singleton_nonempty _) (notMem_erase _ _) (Link.self a)
    (.inl ha) (by simp)

/-- Complete reduction to indecomposable positive full minimizers. -/
theorem full_reduction (bound : ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T →
    a ∈ T → 1 < T.card → Full a b (T.erase a) (steiner T) →
    rho * mst T ≤ steiner T) : Conjecture := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases small : T.card ≤ 1
    · rw [small_mst small, mul_zero]
      exact steiner_nonneg _
    by_cases prime : Indecomposable T
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨b,hb⟩ := full_minimum prime ha (by omega)
      exact bound T a b prime ha (by omega) hb
    · unfold Indecomposable at prime
      push Not at prime
      obtain ⟨U,V,z,hu,hv,he,hzu,hzv,h⟩ := prime
      have m := mst_union hzu hzv
      rw [he] at m
      have s := mul_le_mul_of_nonneg_left m rho_pos.le
      linarith [ih U hu,ih V hv]

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.full_minimum
#print axioms GilbertPollak.Plane.full_reduction
