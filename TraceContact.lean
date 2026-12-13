import TracePlan
import MeshPairs
import MeshDarts
import MeshFaces
import TraceMeet
import TraceEdges

/-! Intersections of distinct intrinsic gaps are exactly the closed bank sides
prescribed by the reciprocal edges. In particular a contact at a vertex alone
cannot introduce a new adjacency. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

/-- A contact determines opposed steps. Any realization of the first step
in its gap contains the given point on its closed side. -/
private theorem contact_rows (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {i j : ℕ} (hne : i ≠ j) {u : G.Point} (hi : G.gap i u) (hj : G.gap j u) :
    ∃ c t : ℂ, BankStep f 0 R.n i c t ∧ BankStep f 0 R.n j t c ∧
      ∀ (z : G.Index) (k : Fin 3), z.1.val = i → G.bank z k →
        G.site z k = c → G.site z (k+1) = t → G.ClosedSide z k u := by
  have bi := G.gap_finite i u hi
  have bj := G.gap_finite j u hj
  obtain ⟨x, hx, ux⟩ := hi
  obtain ⟨y, hy, uy⟩ := hj
  have diff : x.1 ≠ y.1 := fun h => hne (hx.symm.trans ((congrArg Fin.val h).trans hy))
  have ne : x ≠ y := fun h => diff (congrArg Sigma.fst h)
  rcases G.contact_cases (G.simple_of_trace T hf) (G.pairs_of_trace T hf) ne ux uy with
    ⟨d,e,hd,he⟩ | ⟨d,e,hu,m⟩
  · have sx : G.Slot x.1 (G.slot x d) u := ⟨x,d,rfl,rfl,hd⟩
    have sy : G.Slot y.1 (G.slot y e) u := ⟨y,e,rfl,rfl,he⟩
    have bx := reg.separate diff sx sy
    have by' := reg.separate diff.symm sy sx
    have vi : G.Visit i u := ⟨x.1,_,hx,bx,sx⟩
    have vj : G.Visit j u := ⟨y.1,_,hy,by',sy⟩
    have at_site {z : G.Index} {k : Fin 3} (hb : G.bankSlot z.1 (G.slot z k))
        (hc : G.site z k = G.seams.pos u) : G.corner z k = u :=
      reg.across (G.at_slot z k) sx hb bx (hc.trans (G.slot_pos sx))
    obtain ⟨w,hw⟩ := T.common_vertex R.hu (Nat.zero_le i) bi (Nat.zero_le j) bj hne
      (G.visit_member hf vi) (G.visit_member hf vj)
    rcases hw with ⟨si,sj⟩ | ⟨si,sj⟩
    · refine ⟨_,_,si,sj,?_⟩
      intro z k _ hb hc _
      have h := at_site (G.bank_slots hb).1 hc
      exact ⟨h ▸ G.corner_mem z k, by rw [← hc]; exact left_mem_segment ℝ _ _⟩
    · refine ⟨_,_,si,sj,?_⟩
      intro z k _ hb _ ht
      have h := at_site (G.bank_slots hb).2 ht
      exact ⟨h ▸ G.corner_mem z (k+1), by rw [← ht]; exact right_mem_segment ℝ _ _⟩
  · obtain ⟨_,bx,by'⟩ := m.2.2.resolve_left (fun h => diff h.1)
    have si := G.step_of_bank hf bx
    have sj := G.step_of_bank hf by'
    rw [hx] at si
    rw [hy, ← m.1, ← m.2.1] at sj
    refine ⟨_,_,si,sj,?_⟩
    intro z k hz hb hc ht
    have hzy : z.1 ≠ y.1 := fun h => hne (hz.symm.trans ((congrArg Fin.val h).trans hy))
    have mz : G.Match z y k e :=
      ⟨hc.trans m.1, ht.trans m.2.1, .inr ⟨hzy,hb,by'⟩⟩
    have hv := G.opposite_side m hu
    refine ⟨G.matched_mem (G.reverse mz) ⟨uy,openSegment_subset_segment ℝ _ _ hv.2⟩, ?_⟩
    rw [hc,ht]
    exact openSegment_subset_segment ℝ _ _ hu.2

theorem gap_meet (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i j : ℕ) (u : G.Point) (hi : G.gap i u) (hj : G.gap j u) :
    i = j ∨ R.E i j ∨ R.E j i := by
  by_cases h : i = j
  · exact .inl h
  obtain ⟨_,_,si,sj,_⟩ := G.contact_rows T hf reg h hi hj
  exact .inr (T.opposite_rows si sj)

theorem shared_side (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {i j : ℕ} (he : R.E i j) :
    ∃ (x y : G.Index) (d e : Fin 3), x.1.val = i ∧ y.1.val = j ∧
      G.bank x d ∧ G.bank y e ∧ G.Match x y d e ∧
      (∀ u, G.gap i u ∧ G.gap j u ↔ G.ClosedSide x d u) := by
  obtain ⟨c,t,_,si,sj,_⟩ := T.edge_of_E he
  have hne := T.reverse_distinct si sj
  obtain ⟨x,d,hx,bx,xt,xc⟩ := G.bank_of_step hf si
  obtain ⟨y,e,hy,by',yc,yt⟩ := G.bank_of_step hf sj
  have diff : x.1 ≠ y.1 := fun h => hne (hx.symm.trans ((congrArg Fin.val h).trans hy))
  have m : G.Match x y d e :=
    ⟨xt.trans yt.symm, xc.trans yc.symm, .inr ⟨diff,bx,by'⟩⟩
  refine ⟨x,y,d,e,hx,hy,bx,by',m,?_⟩
  intro u
  constructor
  · rintro ⟨hi,hj⟩
    obtain ⟨_,_,si',sj',cover⟩ := G.contact_rows T hf reg hne hi hj
    obtain ⟨hc,ht⟩ := T.unique_edge he si sj si' sj'
    exact cover x d hx bx (xt.trans ht) (xc.trans hc)
  · intro hu
    exact ⟨⟨x,hx,hu.1⟩, ⟨y,hy,G.matched_mem m hu⟩⟩

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.gap_meet
#print axioms GilbertPollak.Plane.Plans.shared_side