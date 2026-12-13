import TracePlan
import MeshOrder
import MeshFaces
import MeshDarts
import TraceJunction

/-! Internal slots of a numbered gap are exactly the centers of the
three-vertex turns in its trace. They stay interior after pasting. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
  (G : Plans R S) {f : ℕ → List ℂ}

private theorem triple {L : List ℂ} (hl : 3 ≤ L.length) :
    ∃ c z d M, L = c::z::d::M := by
  match L with
  | [] => simp at hl
  | [_] => simp at hl
  | [_,_] => simp at hl
  | c::z::d::M => exact ⟨c, z, d, M, rfl⟩

/-- The high slot precedes slot zero in the bank. Thus slot k has
index k+1 in the full row. -/
private theorem middle_of_drop {i : Fin (R.n+1)} {k : ℕ} {c z d : ℂ} {M : List ℂ}
    (h : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k =
      c::z::d::M) : (G i).pos k = z := by
  have hit : ((G i).C.first::(G i).C.inner)[k]? = some z := by
    change (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner)[k+1]? = some z
    rw [← List.getElem?_drop, h]
    rfl
  simpa only [zero_add] using (G i).slots.2.1 k z hit

theorem turn_of_slot (hf : G.Follows f) {i : Fin (R.n+1)} {k : ℕ}
    (hk : k < (G i).C.inner.length) :
    ∃ c d : ℂ, [c,(G i).pos k,d] <:+: f i.val := by
  let row := R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner
  have hl : 3 ≤ (row.drop k).length := by
    simp only [row, List.length_drop, List.length_cons]
    omega
  obtain ⟨c,z,d,M,he⟩ := triple hl
  rw [hf i, G.middle_of_drop (i := i) he]
  refine ⟨c,d,row.take k,M,?_⟩
  rw [List.append_assoc]
  change row.take k ++ (c::z::d::M) = row
  rw [← he, List.take_append_drop]

theorem slot_of_turn (hf : G.Follows f) {i : Fin (R.n+1)} {c z d : ℂ}
    (h : [c,z,d] <:+: f i.val) :
    ∃ k M, k < (G i).C.inner.length ∧ (G i).pos k = z ∧
      (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k =
        c::z::d::M := by
  rw [hf i] at h
  obtain ⟨L,M,he⟩ := h
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have drop : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop L.length =
      c::z::d::M := by
    rw [← he, List.append_assoc, List.drop_append_length]
    rfl
  exact ⟨L.length, M, by omega, G.middle_of_drop drop, drop⟩

/-- The exterior arc starts at the end of the bank and finishes at
the high slot. Each of its slots is incident to an exterior dart. -/
theorem inside_slot (reg : G.Regular) {i k u} (hu : G.Slot i k u) :
    G.inside u ↔ k < (G i).C.inner.length := by
  constructor
  · intro hin
    by_contra! hlow
    have hhigh : k ≤ (G i).last := by
      obtain ⟨x,d,rfl,rfl,_⟩ := hu
      exact G.slot_le x d
    obtain ⟨m, hlo, hhi, hor⟩ : ∃ m, (G i).C.inner.length ≤ m ∧
        m+1 ≤ (G i).last ∧ (k = m ∨ k = m+1) := by
      rcases hhigh.eq_or_lt with he | lt
      · have := G.slot_below i
        exact ⟨k-1, by omega, by omega, .inr (by omega)⟩
      · exact ⟨k, hlow, lt, .inl rfl⟩
    have border : Gap.Border 0 (G i).last m (m+1) :=
      .inl ⟨Nat.zero_le _, rfl, hhi⟩
    obtain ⟨x,d,hx,hs,ht⟩ := G.dart_exists i m (m+1) (((G i).incidence.2 _ _).mpr border).1
    have ho : G.outside x d := by
      unfold outside
      rw [hx, hs, ht]
      exact ⟨hlo, rfl, hhi⟩
    apply hin
    refine ⟨x,d,ho,?_⟩
    rcases hor with he | he
    · have eq : G.corner x d = u := reg.agree ⟨x,d,hx,hs.trans he.symm,rfl⟩ hu
      rw [← eq]
      exact ⟨G.corner_mem _ _, left_mem_segment ℝ _ _⟩
    · have eq : G.corner x (d+1) = u := reg.agree ⟨x,d+1,hx,ht.trans he.symm,rfl⟩ hu
      rw [← eq]
      exact ⟨G.corner_mem _ _, right_mem_segment ℝ _ _⟩
  · intro hk
    rintro ⟨x,d,ho,hpart,hline⟩
    apply G.internal_unmarked i k hk
    rw [← G.slot_pos hu]
    obtain ⟨y,e,_,_,rfl⟩ := hu
    obtain ⟨w, hw⟩ := G.corner_transport hpart
    rw [← hw, G.corner_pos] at hline ⊢
    rcases G.corner_end hline with he | he
    · rw [he]
      exact (G.outside_terminals ho).1
    · rw [he]
      exact (G.outside_terminals ho).2

theorem turn_visit (reg : G.Regular) (hf : G.Follows f) {i : ℕ} (hi : i ≤ R.n)
    {c z d : ℂ} (h : [c,z,d] <:+: f i) :
    ∃ u, G.Visit i u ∧ G.seams.pos u = z ∧ G.inside u := by
  let j : Fin (R.n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨k,_,hk,hz,_⟩ := G.slot_of_turn hf (i := j) h
  obtain ⟨u,hu⟩ := reg.exists_slot j k (hk.le.trans (G.slot_below j).le)
  exact ⟨u, ⟨j,k,rfl,.inr hk.le,hu⟩, (G.slot_pos hu).trans hz, (G.inside_slot reg hu).mpr hk⟩

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.turn_of_slot
#print axioms GilbertPollak.Plane.Plans.slot_of_turn
#print axioms GilbertPollak.Plane.Plans.inside_slot
#print axioms GilbertPollak.Plane.Plans.turn_visit
