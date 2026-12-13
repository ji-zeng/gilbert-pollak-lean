import Follows
import TreePaths

/-! Choose the plans along the recorded contour, retaining the actual
ordered list of tree vertices in every gap. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

theorem Reciprocal.traced_plans (R : Reciprocal a b P l)
    (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) :
    ∃ (f : ℕ → List ℂ) (G : Plans R S), RootTrace R S f ∧ G.Follows f := by
  obtain ⟨f,tr,rows⟩ := R.tree_paths T many
  have H (i : Fin (R.n + 1)) :
      ∃ (W : Plan S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i)),
        f i = R.p (Network.nextMark R.n i)::W.C.first::W.C.inner := by
    have hi := Nat.le_of_lt_succ i.isLt
    obtain ⟨_,x,L,he,path,free,hn⟩ := rows i hi
    have hnext : Network.nextMark R.n i ≤ R.n := by unfold Network.nextMark; split <;> omega
    obtain ⟨hc,hm,hp⟩ := T.obstacle_laws
    have hf : ∃ K, Fill (insert a P) (R.p (Network.nextMark R.n i)) x L (R.p i) K := by
      cases path with
      | last => exact (hn rfl).elim
      | step _ corner tail =>
        exact fill_corner hc hp hm (R.site_mem hnext) (R.site_mem hi) corner tail
          (fun z hz => free z (by rw [List.dropLast_cons_cons]; exact List.mem_cons.mpr (Or.inr hz)))
    obtain ⟨K,hK⟩ := hf
    obtain ⟨marks,last⟩ := hK.endpoints (R.site_mem hi)
    have ne : R.p (Network.nextMark R.n i) ≠ R.p i := by
      intro eq
      have hh := R.sites_distinct T.frame_edge.2.2.1 ⟨Nat.zero_le _,hnext⟩ ⟨Nat.zero_le _,hi⟩ eq
      have hlen := R.layout.disk.lt
      unfold Network.nextMark at hh
      split at hh <;> omega
    have hne : K ≠ [] := by rintro rfl; exact ne (by simpa using last)
    obtain ⟨t,ht⟩ := hK.fans path
    obtain ⟨p,hp⟩ := register_exists path last
    exact ⟨⟨⟨x,L,K,path,free,hK,marks,last,hne⟩,t,ht,p,hp⟩,he⟩
  choose G hg using H
  exact ⟨f,G,tr,hg⟩

namespace Plans
variable (G : Plans R S) {f : ℕ → List ℂ}

def Visit (i : ℕ) (u : G.Point) : Prop :=
  ∃ (j : Fin (R.n+1)) (k : ℕ), j.val=i ∧ G.bankSlot j k ∧ G.Slot j k u

theorem visit_gap {i : ℕ} {u : G.Point} (h : G.Visit i u) : G.gap i u := by
  obtain ⟨j,k,rfl,_,h⟩ := h
  exact G.slot_gap h

theorem visit_member (hf : G.Follows f) {i : ℕ} {u : G.Point} (h : G.Visit i u) :
    G.seams.pos u ∈ f i := by
  obtain ⟨j,k,rfl,hk,hu⟩ := h
  rw [hf j,G.slot_pos hu]
  rcases hk with h|h
  · rw [h,show (G j).pos (G j).last = _ from (G j).slots.first.1]
    exact List.mem_cons_self
  · have hl : k < ((G j).C.first::(G j).C.inner).length := by simp; omega
    have hg := (G j).slots.2.1 k _ (List.getElem?_eq_getElem hl)
    rw [zero_add] at hg
    rw [hg]
    exact List.mem_cons.mpr (.inr (List.getElem_mem hl))

theorem slot_end (i : Fin (R.n+1)) :
    (G i).pos (G i).C.inner.length = R.p i := by
  have he := (G i).C.stop
  rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at he
  have h := (G i).slots.2.2 _ _ he
  rwa [Nat.add_sub_cancel] at h

theorem slot_below (i : Fin (R.n+1)) : (G i).C.inner.length < (G i).last :=
  Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (G i).C.nonempty)

theorem internal_unmarked (i : Fin (R.n+1)) (k : ℕ) (hk : k < (G i).C.inner.length) :
    (G i).pos k ∉ insert a P := by
  let L := (G i).C.first::(G i).C.inner
  have h : k < L.length := by simpa [L] using hk.le
  have e := (G i).slots.2.1 k _ (List.getElem?_eq_getElem h)
  rw [zero_add] at e
  rw [e]
  apply (G i).C.junctions
  have hh : k < L.dropLast.length := by simpa [L] using hk
  simpa only [List.getElem_dropLast] using (List.getElem_mem hh)

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Reciprocal.traced_plans
#print axioms GilbertPollak.Plane.Plans.internal_unmarked
