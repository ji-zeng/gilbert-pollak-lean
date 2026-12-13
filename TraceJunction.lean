import TreePaths

/-!
Junctions in the ordered bank walks. Every internal visit is the center
of a fork with exactly three incident rows. Conversely every triangle
in the reciprocal edge set records one of these forks.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane.Traces
open Rows Gap

variable {u a b c d z : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
  {i k j s t w : ℕ} {E F : Edges} {P Q : Finset ℂ} {l r : ℝ}
  {S U : Set ℂ} {f g : ℕ → List ℂ}

/-- The three reciprocal labels occur in order and the three physical
angles have the corresponding order. The interval bounds restrict the
row function to precisely the part specified by the recursive trace. -/
structure Junction (_T : Traces u p X Y i j E a b P l S f) (z : ℂ) (s t w : ℕ) :
    Prop where
  lo : i ≤ s
  st : s < t
  tw : t < w
  hi : w ≤ j
  left : E s t
  right : E t w
  base : E s w
  mem : z ∈ S
  not_anchor : z ≠ a
  only : ∀ m, i ≤ m → m ≤ j → z ∈ f m → m = s ∨ m = t ∨ m = w
  turns : ∃ a c d : ℂ, a ≠ z ∧ c ≠ z ∧ d ≠ z ∧
    [c,z,a] <:+: f s ∧ [d,z,c] <:+: f t ∧ [a,z,d] <:+: f w ∧
    ray z a + ray z c + ray z d = 0 ∧
    0 < area c z a ∧ 0 < area d z c ∧ 0 < area a z d

/-- The rows containing a given junction are exactly its three bank rows. -/
theorem Junction.mem_iff {T : Traces u p X Y i j E a b P l S f}
    (J : T.Junction z s t w) (m : ℕ) (lo : i ≤ m) (hi : m ≤ j) :
    z ∈ f m ↔ m = s ∨ m = t ∨ m = w := by
  refine ⟨J.only m lo hi, ?_⟩
  obtain ⟨_, _, _, _, _, _, hs, ht, hw, _⟩ := J.turns
  rintro (rfl | rfl | rfl)
  · exact hs.subset (by simp)
  · exact ht.subset (by simp)
  · exact hw.subset (by simp)

private theorem Junction.enlarge {T : Traces u p X Y i j E a b P l S f}
    (J : T.Junction z s t w) {i' j' : ℕ}
    (H : Traces u p X Y i' j' F c d Q r U g)
    (lower : i' ≤ i) (upper : j ≤ j') (sub : ∀ x y, E x y → F x y)
    (grow : ∀ m, i ≤ m → m ≤ j → f m <:+: g m)
    (mem : z ∈ U) (ne : z ≠ c)
    (back : ∀ m, i' ≤ m → m ≤ j' → z ∈ g m → i ≤ m ∧ m ≤ j ∧ z ∈ f m) :
    H.Junction z s t w := by
  refine ⟨lower.trans J.lo, J.st, J.tw, J.hi.trans upper, sub _ _ J.left,
    sub _ _ J.right, sub _ _ J.base, mem, ne, ?_, ?_⟩
  · intro m hlo hhi hm
    obtain ⟨hl, hr, hz⟩ := back m hlo hhi hm
    exact J.only m hl hr hz
  · obtain ⟨a', c', d', ha, hc, hd, hs, ht, hw, hrest⟩ := J.turns
    have h₁ := J.lo
    have h₂ := J.st
    have h₃ := J.tw
    have h₄ := J.hi
    exact ⟨a', c', d', ha, hc, hd, hs.trans (grow _ J.lo (by omega)),
      ht.trans (grow _ (by omega) (by omega)), hw.trans (grow _ (by omega) J.hi), hrest⟩

private theorem short_row {x y : ℂ} (h : [x,z,y] <:+: [a,b]) : False := by
  have hl := h.length_le
  simp at hl

/-- Splicing at b introduces at most one new centered triple. -/
private theorem splice {x y : ℂ} (L R : List ℂ) (h : [x,z,y] <:+: L ++ b :: R) :
    z = b ∨ [x,z,y] <:+: L ++ [b] ∨ [x,z,y] <:+: b :: R := by
  induction L with
  | nil => exact Or.inr (Or.inr h)
  | cons a L ih =>
    rw [List.cons_append, List.infix_cons_iff] at h
    rcases h with ⟨K, h⟩ | h
    · cases L with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact Or.inl h.2.1
      | cons c L =>
        cases L with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, _⟩
          exact Or.inr (Or.inl List.infix_rfl)
        | cons d L =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, _⟩
          exact Or.inr (Or.inl ⟨[], L ++ [b], rfl⟩)
    · rcases ih h with he | hl | hr
      · exact Or.inl he
      · exact Or.inr (Or.inl (List.infix_cons hl))
      · exact Or.inr (Or.inr hr)

private theorem base_side {D : Weight} (h : Disk D i j E) : E i j := by
  cases h with
  | side => exact ⟨rfl, rfl⟩
  | split => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private def merge (E F : Edges) (i j : ℕ) : Edges :=
  fun x y => E x y ∨ F x y ∨ (x = i ∧ y = j)

/-- A three-cycle in the reciprocal disk lies in one child disk or is
the triangle used to attach them. This uses only the ordered intervals. -/
private theorem split_triangle {D : Weight} (L : Disk D i k E) (R : Disk D k j F)
    (h₁ : merge E F i j s t) (h₂ : merge E F i j t w) (h₃ : merge E F i j s w) :
    (E s t ∧ E t w ∧ E s w) ∨ (F s t ∧ F t w ∧ F s w) ∨
      (s = i ∧ t = k ∧ w = j) := by
  have hik := L.lt
  have hkj := R.lt
  have lt {x y : ℕ} (h : merge E F i j x y) : x < y := by
    rcases h with h | h | h
    · exact (L.bounds h).2.1
    · exact (R.bounds h).2.1
    · omega
  have hl {x y : ℕ} (h : merge E F i j x y) (hy : y ≤ k) : E x y := by
    rcases h with h | h | h
    · exact h
    · have := R.bounds h
      omega
    · omega
  have hr {x y : ℕ} (h : merge E F i j x y) (hx : k ≤ x) : F x y := by
    rcases h with h | h | h
    · have := L.bounds h
      omega
    · exact h
    · omega
  have hst := lt h₁
  have htw := lt h₂
  rcases h₃ with h | h | h
  · have := L.bounds h
    exact Or.inl ⟨hl h₁ (by omega), hl h₂ (by omega), h⟩
  · have := R.bounds h
    exact Or.inr (Or.inl ⟨hr h₁ (by omega), hr h₂ (by omega), h⟩)
  · have htk : t ≤ k := by
      rcases h₁ with e | e | e
      · exact (L.bounds e).2.2
      · have := R.bounds e
        omega
      · omega
    have hkt : k ≤ t := by
      rcases h₂ with e | e | e
      · have := L.bounds e
        omega
      · exact (R.bounds e).1
      · omega
    exact Or.inr (Or.inr ⟨h.1, le_antisymm htk hkt, h.2⟩)

private theorem splice_rows {L R K : List ℂ} {x y : ℂ}
    (hl : ∃ L', L = L' ++ [b]) (hr : ∃ R', R = b :: R')
    (he : K = L ++ R.tail) (h : [x,z,y] <:+: K) :
    z = b ∨ [x,z,y] <:+: L ∨ [x,z,y] <:+: R := by
  obtain ⟨L', rfl⟩ := hl
  obtain ⟨R', rfl⟩ := hr
  rw [he, List.tail_cons, List.append_assoc] at h
  exact splice L' R' h

private def Classifies (T : Traces u p X Y i j E a b P l S f) : Prop :=
  (∀ m, i ≤ m → m ≤ j → ∀ x z y : ℂ, [x,z,y] <:+: f m →
    ∃ s t w, T.Junction z s t w) ∧
  (∀ s t w, E s t → E t w → E s w → ∃ z, T.Junction z s t w)

private theorem classify (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1) :
    Classifies T := by
  induction T with
  | @tip i a b f _ _ _ fi fj =>
    constructor
    · intro m lo hi x z y hm
      rcases (show m = i ∨ m = i+1 by omega) with rfl | rfl
      · rw [fi] at hm
        exact (short_row hm).elim
      · rw [fj] at hm
        exact (short_row hm).elim
    · rintro s t w ⟨_, ht⟩ ⟨ht', _⟩ _
      omega
  | @fork i k j E F a b c d P Q l r S U f g h hab base tl tr dis bal pos sib stem
      gi hj hk gk fi fj fk fl fr ih ir =>
    let H := Traces.fork (f := f) hab base tl tr dis bal pos sib stem gi hj hk gk fi fj fk fl fr
    change Classifies H
    have L := tl.embedded.layout.disk
    have R := tr.embedded.layout.disk
    have hik := L.lt
    have hkj := R.lt
    obtain ⟨Li, Lk, egi, egk⟩ := tl.endpoints
    obtain ⟨Rk, Rj, ehk, ehj⟩ := tr.endpoints
    have joint : f k = Rk ++ d :: b :: c :: Lk := by
      rw [fk, ehk, egk, List.append_assoc]
      rfl
    have growL (m : ℕ) (lo : i ≤ m) (hi : m ≤ k) : g m <:+: f m := by
      rcases lo.eq_or_lt with he | lo
      · subst m
        rw [fi]
        exact List.infix_append_left
      rcases hi.eq_or_lt with he | hi
      · subst m
        rw [egk, joint]
        exact ⟨Rk ++ [d], [], by simp⟩
      rw [fl m lo hi]
    have growR (m : ℕ) (lo : k ≤ m) (hi : m ≤ j) : h m <:+: f m := by
      rcases lo.eq_or_lt with he | lo
      · subst m
        rw [fk]
        exact List.infix_append_left
      rcases hi.eq_or_lt with he | hi
      · subst m
        rw [fj]
        exact List.infix_cons List.infix_rfl
      rw [fr m lo hi]
    -- Every occurrence is inherited from an old row, except for the
    -- newly attached anchor. At the middle row both children contribute.
    have origin (m : ℕ) (lo : i ≤ m) (hi : m ≤ j) (z : ℂ) (hm : z ∈ f m) :
        z = a ∨ (i ≤ m ∧ m ≤ k ∧ z ∈ g m) ∨ (k ≤ m ∧ m ≤ j ∧ z ∈ h m) := by
      rcases lo.eq_or_lt with he | lo
      · subst m
        rw [fi, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h => Or.inr (Or.inl ⟨le_rfl, hik.le, h⟩)) Or.inl
      rcases hi.eq_or_lt with he | hi
      · subst m
        rw [fj, List.mem_cons] at hm
        exact hm.elim Or.inl (fun h => Or.inr (Or.inr ⟨hkj.le, le_rfl, h⟩))
      rcases lt_trichotomy m k with lt | eq | gt
      · rw [fl m lo lt] at hm
        exact Or.inr (Or.inl ⟨lo.le, lt.le, hm⟩)
      · subst m
        rw [fk, List.mem_append] at hm
        rcases hm with hm | hm
        · exact Or.inr (Or.inr ⟨le_rfl, hi.le, hm⟩)
        · exact Or.inr (Or.inl ⟨lo.le, le_rfl, List.mem_of_mem_tail hm⟩)
      · rw [fr m gt hi] at hm
        exact Or.inr (Or.inr ⟨gt.le, hi.le, hm⟩)
    have center : H.Junction b i k j := by
      refine ⟨le_rfl, hik, hkj, le_rfl, Or.inl (base_side L),
        Or.inr (Or.inl (base_side R)), Or.inr (Or.inr ⟨rfl, rfl⟩),
        Or.inl (right_mem_segment ℝ a b), hab.symm, ?_, ?_⟩
      · intro m lo hi hm
        rcases origin m lo hi b hm with eq | ⟨h₁,h₂,hg⟩ | ⟨h₁,h₂,hh⟩
        · exact (hab eq.symm).elim
        · have := (tl.anchor m h₁ h₂).mp hg
          omega
        · exact Or.inr ((tr.anchor m h₁ h₂).mp hh)
      · obtain ⟨turnL, turnM, turnR⟩ :=
          Embedded.fork_angles hu hab tl.embedded tr.embedded bal pos
        refine ⟨a, c, d, hab, tl.embedded.layout.full.ne.symm,
          tr.embedded.layout.full.ne.symm, ?_, ?_, ?_, bal, turnL.1, turnM.1, turnR.1⟩
        · rw [fi, egi]
          exact ⟨Li, [], by simp⟩
        · rw [joint]
          exact ⟨Rk, Lk, by simp⟩
        · rw [fj, ehj]
          exact ⟨[], Rj, rfl⟩
    have outside : a ∉ S ∪ U := fun ha => hab (stem a (left_mem_segment ℝ a b) ha)
    -- An old junction cannot be the shared anchor of the child trees.
    -- Thus neither its sibling nor the new stem contributes any new row.
    have liftL {z : ℂ} {s t w : ℕ} (J : tl.Junction z s t w) : H.Junction z s t w := by
      have ne : z ≠ a := fun he => outside (Or.inl (he ▸ J.mem))
      refine J.enlarge H le_rfl hkj.le (fun _ _ h => Or.inl h) growL
        (Or.inr (Or.inl J.mem)) ne ?_
      intro m lo hi hm
      rcases origin m lo hi z hm with eq | h | ⟨h₁,h₂,hh⟩
      · exact (ne eq).elim
      · exact h
      · exact (J.not_anchor (sib z J.mem (tr.support m h₁ h₂ z hh))).elim
    have liftR {z : ℂ} {s t w : ℕ} (J : tr.Junction z s t w) : H.Junction z s t w := by
      have ne : z ≠ a := fun he => outside (Or.inr (he ▸ J.mem))
      refine J.enlarge H hik.le le_rfl (fun _ _ h => Or.inr (Or.inl h)) growR
        (Or.inr (Or.inr J.mem)) ne ?_
      intro m lo hi hm
      rcases origin m lo hi z hm with eq | ⟨h₁,h₂,hg⟩ | h
      · exact (ne eq).elim
      · exact (J.not_anchor (sib z (tl.support m h₁ h₂ z hg) J.mem)).elim
      · exact h
    constructor
    · intro m lo hi x z y hm
      have left (m : ℕ) (low : i ≤ m) (high : m ≤ k) (hm : [x,z,y] <:+: g m) :
          ∃ s t w, H.Junction z s t w := by
        obtain ⟨s,t,w,h⟩ := ih.1 m low high x z y hm
        exact ⟨s,t,w,liftL h⟩
      have right (m : ℕ) (low : k ≤ m) (high : m ≤ j) (hm : [x,z,y] <:+: h m) :
          ∃ s t w, H.Junction z s t w := by
        obtain ⟨s,t,w,h⟩ := ir.1 m low high x z y hm
        exact ⟨s,t,w,liftR h⟩
      have at_center (he : z = b) : ∃ s t w, H.Junction z s t w :=
        ⟨i,k,j,he.symm ▸ center⟩
      rcases lo.eq_or_lt with he | lo
      · subst m
        rcases splice_rows (R := [b,a]) gi ⟨[a], rfl⟩ fi hm with eq | h | h
        · exact at_center eq
        · exact left i le_rfl hik.le h
        · exact (short_row h).elim
      rcases hi.eq_or_lt with he | hi
      · subst m
        have he : f j = [a,b] ++ (h j).tail := by rw [fj, ehj]; rfl
        rcases splice_rows (L := [a,b]) ⟨[a], rfl⟩ hj he hm with eq | h | h
        · exact at_center eq
        · exact (short_row h).elim
        · exact right j hkj.le le_rfl h
      rcases lt_trichotomy m k with lt | eq | gt
      · rw [fl m lo lt] at hm
        exact left m lo.le lt.le hm
      · subst m
        rcases splice_rows hk gk fk hm with eq | h | h
        · exact at_center eq
        · exact right k le_rfl hkj.le h
        · exact left k hik.le le_rfl h
      · rw [fr m gt hi] at hm
        exact right m gt.le hi.le hm
    · intro s t w h₁ h₂ h₃
      rcases split_triangle L R h₁ h₂ h₃ with ⟨e₁,e₂,e₃⟩ | ⟨e₁,e₂,e₃⟩ | ⟨hs,ht,hw⟩
      · obtain ⟨z,J⟩ := ih.2 s t w e₁ e₂ e₃
        exact ⟨z, liftL J⟩
      · obtain ⟨z,J⟩ := ir.2 s t w e₁ e₂ e₃
        exact ⟨z, liftR J⟩
      · subst s t w
        exact ⟨b, center⟩

/-- Every centered triple in a bank row identifies a trivalent junction. -/
theorem junction_of_internal (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1)
    {m : ℕ} (hm : i ≤ m) (hm' : m ≤ j) {x z y : ℂ} (h : [x,z,y] <:+: f m) :
    ∃ s t w, T.Junction z s t w :=
  (classify T hu).1 m hm hm' x z y h

/-- The three edges of each reciprocal triangle identify a physical fork. -/
theorem junction_of_triangle (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1)
    {s t w : ℕ} (h₁ : E s t) (h₂ : E t w) (h₃ : E s w) :
    ∃ z, T.Junction z s t w :=
  (classify T hu).2 s t w h₁ h₂ h₃

end GilbertPollak.Plane.Traces

#print axioms GilbertPollak.Plane.Traces.Junction.mem_iff
#print axioms GilbertPollak.Plane.Traces.junction_of_internal
#print axioms GilbertPollak.Plane.Traces.junction_of_triangle
