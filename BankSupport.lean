import MeshCone
import ThreeAngles
import TraceTurns
import MeshPairs
import MeshFaces

/-!
Support along a directed bank edge. At an endpoint, the slot registration
identifies that edge with one of the two arms of the original bank turn.
Every incident triangle from the same gap lies in its closed sector.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap Set
open scoped Classical

variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}
  (G : Plans R S) {f : ℕ → List ℂ}

/-- In the row of a gap the last slot precedes slot zero. At an internal
slot the next two entries of the dropped row are the slot and its successor. -/
theorem registered_turn (i : Fin (R.n+1)) (k : ℕ) (hk : k < (G i).C.inner.length) :
    ∃ M, (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k =
      (G i).pos (if k = 0 then (G i).last else k-1)::(G i).pos k::(G i).pos (k+1)::M := by
  let row := R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner
  have entry (j : ℕ) (hj : j ≤ (G i).C.inner.length) : row[j+1]? = some ((G i).pos j) := by
    have hlen : j < ((G i).C.first::(G i).C.inner).length := by
      rw [List.length_cons]
      exact Nat.lt_succ_of_le hj
    have h := List.getElem?_eq_getElem hlen
    have reg := (G i).slots.2.1 j _ h
    rw [zero_add] at reg
    exact h.trans (congrArg some reg.symm)
  have prev : row[k]? = some ((G i).pos (if k = 0 then (G i).last else k-1)) := by
    cases k with
    | zero => exact congrArg some (G i).slots.first.1.symm
    | succ j => exact entry j (by omega)
  have step {j : ℕ} {v : ℂ} (h : row[j]? = some v) : row.drop j = v :: row.drop (j+1) := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact List.drop_eq_getElem_cons hl
  refine ⟨row.drop (k+3), ?_⟩
  change row.drop k = _
  rw [step prev, step (entry k hk.le), step (entry (k+1) hk)]

private theorem support_at_slot (reg : G.Regular) {i : Fin (R.n+1)} {k : ℕ} {u : G.Point}
    (hu : G.Slot i k u) (hk : k < (G i).C.inner.length) {y : G.Index}
    (he : y.1 = i) (hy : u ∈ G.seams.part y) {z : ℂ} (hz : z ∈ G.triangle y) :
    ClosedAngle ((G i).pos (if k = 0 then (G i).last else k-1))
      ((G i).pos k) ((G i).pos (k+1)) z := by
  obtain ⟨M, hM⟩ := G.registered_turn i k hk
  have fan := (G.fan_at_slot reg hk hu hM).1 z
  obtain ⟨x,d,_,_,rfl⟩ := hu
  obtain ⟨e,hc⟩ := G.corner_transport hy
  have h := G.side_support y (e+2) hz
  rw [show e+2+1 = e by fin_cases e <;> rfl] at h
  exact fan.mpr ⟨y,e,he,hc,h,G.side_support y e hz⟩

/-- All triangles of the same gap incident to an interior point of a
closed bank side lie to its left, including at a junction of the tree. -/
theorem bank_support (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {x : G.Index} {d : Fin 3} {u : G.Point} (hb : G.bank x d)
    (hu : G.ClosedSide x d u) (hi : G.inside u) {y : G.Index} (he : y.1 = x.1)
    (hy : u ∈ G.seams.part y) {z : ℂ} (hz : z ∈ G.triangle y) :
    0 ≤ area (G.site x d) (G.site x (d+1)) z := by
  have line := hu.2
  rw [← insert_endpoints_openSegment] at line
  rcases line with h | h | h
  · have slot : G.Slot x.1 (G.slot x d) u :=
      ⟨x,d,rfl,rfl,G.seams.injective x (G.corner_mem _ _) hu.1 (Eq.symm h)⟩
    have hk := (G.inside_slot reg slot).mp hi
    have angle := G.support_at_slot reg slot hk he hy hz
    rcases hb with ⟨hl,_⟩ | ⟨_,ht⟩
    · rw [hl] at hk
      exact (not_lt_of_ge (G.slot_below x.1).le hk).elim
    · unfold site
      rw [ht]
      exact angle.2
  · have slot : G.Slot x.1 (G.slot x (d+1)) u :=
      ⟨x,d+1,rfl,rfl,G.seams.injective x (G.corner_mem _ _) hu.1 (Eq.symm h)⟩
    have hk := (G.inside_slot reg slot).mp hi
    have angle := G.support_at_slot reg slot hk he hy hz
    have prev : (if G.slot x (d+1) = 0 then (G x.1).last else G.slot x (d+1)-1) =
        G.slot x d := by
      rcases hb with ⟨hl,ht⟩ | ⟨_,ht⟩
      · simp [ht, hl]
      · simp [ht]
    rw [prev] at angle
    exact angle.1
  · have hp := G.pairs_of_trace T hf
    have hxy : x = y := by
      by_contra hn
      obtain ⟨e,m⟩ := G.open_match (G.simple_of_trace T hf) hp hn ⟨hu.1,h⟩ hy
      obtain ⟨j,hj,_,hj'⟩ := hp x d hb
      exact hj ((hj' y e m).symm.trans he)
    subst y
    exact G.side_support x d hz

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.registered_turn
#print axioms GilbertPollak.Plane.Plans.bank_support
