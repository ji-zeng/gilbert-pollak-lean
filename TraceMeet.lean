import TraceEdges
import TraceJunction

/-!
Distinct bank walks through one tree vertex traverse a common edge in
opposite directions. At a junction this follows from the three turns.
At a leaf there are only two possible rows, so the mate of any incident
step must be in the other row.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane.Traces
open Rows Gap

variable {u a b z : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
  {i j : ℕ} {E : Edges} {P : Finset ℂ} {l : ℝ} {S : Set ℂ}
  {f : ℕ → List ℂ}

private theorem turn_steps {x y : ℂ} {L : List ℂ} (h : [x,z,y] <:+: L) :
    [x,z] <:+: L ∧ [z,y] <:+: L :=
  ⟨(show [x,z] <:+: [x,z,y] from ⟨[], [y], rfl⟩).trans h,
    (show [z,y] <:+: [x,z,y] from ⟨[x], [], rfl⟩).trans h⟩

private theorem trail_visit {t : ℂ} {L : List ℂ} (path : Trail S P a b L t)
    (hz : z ∈ a :: b :: L) :
    (z = a ∨ z = t ∨ ∃ x y, [x,z,y] <:+: a :: b :: L) ∧
      ∃ w, [z,w] <:+: a :: b :: L ∨ [w,z] <:+: a :: b :: L := by
  induction path with
  | @last a b _ =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.inl rfl, b, .inl List.infix_rfl⟩
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨.inr (.inl rfl), a, .inr List.infix_rfl⟩
  | @step a b c t L _ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.inl rfl, b, .inl ⟨[], c::L, rfl⟩⟩
    obtain ⟨h, w, hw⟩ := ih hz
    refine ⟨?_, w, hw.imp List.infix_cons List.infix_cons⟩
    rcases h with rfl | he | ⟨x,y,h⟩
    · exact .inr (.inr ⟨a,c,[], L, rfl⟩)
    · exact .inr (.inl he)
    · exact .inr (.inr ⟨x,y,List.infix_cons h⟩)

private theorem leaf_visit (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1)
    (leaf : ¬ ∃ s t w, T.Junction z s t w) {m : ℕ} (lo : i ≤ m) (hi : m ≤ j)
    (hm : z ∈ f m) :
    (z = a ∨ ∃ k, i < k ∧ k ≤ j ∧ p k = z ∧ (m = k ∨ m+1 = k)) ∧
      ∃ w, [z,w] <:+: f m ∨ [w,z] <:+: f m := by
  have lt := T.embedded.layout.disk.lt
  have row : ∃ (x y t : ℂ) (L : List ℂ), f m = x :: y :: L ∧
      Trail S (insert a P) x y L t ∧
      (x = a ∨ (m < j ∧ x = p (m+1))) ∧ (t = a ∨ (i < m ∧ t = p m)) := by
    obtain ⟨⟨x,L,fi,left,_⟩, ⟨K,fj,right,_⟩, middle⟩ := T.routes hu
    rcases lo.eq_or_lt with he | lo
    · subst m
      exact ⟨_,_,_,_,fi,left,.inr ⟨lt,rfl⟩,.inl rfl⟩
    rcases hi.eq_or_lt with he | hi
    · subst m
      exact ⟨_,_,_,_,fj,right,.inl rfl,.inr ⟨lt,rfl⟩⟩
    obtain ⟨y,M,fm,mid,_⟩ := middle m lo hi
    exact ⟨_,_,_,_,fm,mid,.inr ⟨hi,rfl⟩,.inr ⟨lo,rfl⟩⟩
  obtain ⟨x,y,t,L,hf,path,hx,ht⟩ := row
  rw [hf] at hm ⊢
  obtain ⟨visit, edge⟩ := trail_visit path hm
  refine ⟨?_, edge⟩
  rcases visit with rfl | rfl | ⟨v,w,turn⟩
  · rcases hx with he | ⟨h,he⟩
    · exact .inl he
    · exact .inr ⟨m+1, by omega, h, he.symm, .inr rfl⟩
  · rcases ht with he | ⟨h,he⟩
    · exact .inl he
    · exact .inr ⟨m, h, hi, he.symm, .inl rfl⟩
  · rw [← hf] at turn
    exact (leaf (T.junction_of_internal hu lo hi turn)).elim

/-- Two different rows meeting at a vertex share an edge there. -/
theorem common_vertex (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1)
    {r s : ℕ} (hr : i ≤ r) (hr' : r ≤ j) (hs : i ≤ s) (hs' : s ≤ j)
    (hne : r ≠ s) {z : ℂ} (zr : z ∈ f r) (zs : z ∈ f s) :
    ∃ w, (BankStep f i j r z w ∧ BankStep f i j s w z) ∨
      (BankStep f i j r w z ∧ BankStep f i j s z w) := by
  by_cases hj : ∃ l m n, T.Junction z l m n
  · obtain ⟨l,m,n,J⟩ := hj
    obtain ⟨x,y,v,_,_,_,hl,hm,hn,_⟩ := J.turns
    obtain ⟨l₁,l₂⟩ := turn_steps hl
    obtain ⟨m₁,m₂⟩ := turn_steps hm
    obtain ⟨n₁,n₂⟩ := turn_steps hn
    rcases J.only r hr hr' zr with er | er | er <;>
      rcases J.only s hs hs' zs with es | es | es <;> subst r s <;> try exact (hne rfl).elim
    · exact ⟨y, .inr ⟨⟨hr,hr',l₁⟩,hs,hs',m₂⟩⟩
    · exact ⟨x, .inl ⟨⟨hr,hr',l₂⟩,hs,hs',n₁⟩⟩
    · exact ⟨y, .inl ⟨⟨hr,hr',m₂⟩,hs,hs',l₁⟩⟩
    · exact ⟨v, .inr ⟨⟨hr,hr',m₁⟩,hs,hs',n₂⟩⟩
    · exact ⟨x, .inr ⟨⟨hr,hr',n₁⟩,hs,hs',l₂⟩⟩
    · exact ⟨v, .inl ⟨⟨hr,hr',n₂⟩,hs,hs',m₁⟩⟩
  obtain ⟨whereR, w, edge⟩ := leaf_visit T hu hj hr hr' zr
  have other {m : ℕ} (lo : i ≤ m) (hi : m ≤ j) (hm : z ∈ f m) (ne : r ≠ m) : m = s := by
    by_cases ha : z = a
    · subst z
      have := (T.anchor r hr hr').mp zr
      have := (T.anchor s hs hs').mp zs
      have := (T.anchor m lo hi).mp hm
      omega
    obtain ⟨k,hk,hk',ek,rk⟩ := whereR.resolve_left ha
    have rows {t : ℕ} (ht : i ≤ t) (ht' : t ≤ j) (zt : z ∈ f t) :
        t = k ∨ t+1 = k := by
      obtain ⟨n,hn,hn',en,tn⟩ := (leaf_visit T hu hj ht ht' zt).1.resolve_left ha
      have eq := T.embedded.layout.injOn ⟨hn,hn'⟩ ⟨hk,hk'⟩ (en.trans ek.symm)
      exact eq ▸ tn
    have := rows hs hs' zs
    have := rows lo hi hm
    omega
  rcases edge with edge | edge
  · have e : BankStep f i j r z w := ⟨hr,hr',edge⟩
    obtain ⟨m, mate, _⟩ := T.reverse_row e
    have eq := other mate.1 mate.2.1 (mate.2.2.subset (by simp)) (T.reverse_distinct e mate)
    exact ⟨w, .inl ⟨e, eq ▸ mate⟩⟩
  · have e : BankStep f i j r w z := ⟨hr,hr',edge⟩
    obtain ⟨m, mate, _⟩ := T.reverse_row e
    have eq := other mate.1 mate.2.1 (mate.2.2.subset (by simp)) (T.reverse_distinct e mate)
    exact ⟨w, .inr ⟨e, eq ▸ mate⟩⟩

end GilbertPollak.Plane.Traces

#print axioms GilbertPollak.Plane.Traces.common_vertex
