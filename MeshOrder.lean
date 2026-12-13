import MeshBase

/-! The ordered triangle corners at a numbered slot and at a pasted boundary mark. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

/-- The fan from an outgoing perimeter dart to an incoming perimeter dart. -/
structure OrderLink (x y : G.Index) (d e : Fin 3) (u : G.Point) where
  n : ℕ
  c : ℕ → G.Index × Fin 3
  first : c 0 = (x,d)
  last : c n = (y,e+1)
  corner : ∀ i ≤ n, G.corner (c i).1 (c i).2 = u
  inj : ∀ i ≤ n, ∀ j ≤ n, c i = c j → i = j
  cover : ∀ v w, G.corner v w = u → ∃ i ≤ n, c i = (v,w)
  step : ∀ i < n, G.Match (c i).1 (c (i+1)).1 ((c i).2+2) (c (i+1)).2

/-- The fan before gluing the banks, from the successor to the predecessor. -/
structure SlotOrder (i : Fin (R.n + 1)) (k : ℕ) where
  n : ℕ
  c : ℕ → G.Index × Fin 3
  gap : ∀ t ≤ n, (c t).1.1 = i
  slot : ∀ t ≤ n, G.slot (c t).1 (c t).2 = k
  first : Gap.Border 0 (G i).last k (G.slot (c 0).1 ((c 0).2+1))
  last : Gap.Border 0 (G i).last (G.slot (c n).1 ((c n).2+2)) k
  inj : ∀ r ≤ n, ∀ t ≤ n, c r = c t → r = t
  cover : ∀ (v : G.Index) w, v.1 = i → G.slot v w = k → ∃ t ≤ n, c t = (v,w)
  step : ∀ t < n, G.Match (c t).1 (c (t+1)).1 ((c t).2+2) (c (t+1)).2

/- The rays have a bounded, strictly increasing rank around a fixed
slot. Reversing the nonperimeter darts gives predecessor and successor.
Induction down the ranks rules out a second component. -/
private theorem chain {X : Type} (out inc rank : X → ℕ) (M : ℕ)
    (first : X) (last : X → Prop) (ho : Function.Injective out)
    (grow : ∀ x y, inc x = out y → rank x < rank y)
    (bound : ∀ x, rank x ≤ M)
    (succ : ∀ x, ¬last x → ∃ y, inc x = out y)
    (pred : ∀ y, y ≠ first → ∃ x, inc x = out y)
    (endpt : ∀ x, last x → ∀ y, inc x ≠ out y) :
    ∃ (n : ℕ) (c : ℕ → X), c 0 = first ∧ last (c n) ∧
      (∀ r ≤ n, ∀ t ≤ n, c r = c t → r = t) ∧
      (∀ x, ∃ t ≤ n, c t = x) ∧ ∀ t < n, inc (c t) = out (c (t+1)) := by
  have extend (x : X) : ∃ y, ¬last x → inc x = out y := by
    by_cases h : last x
    · exact ⟨x, fun hn => (hn h).elim⟩
    obtain ⟨y,hy⟩ := succ x h
    exact ⟨y, fun _ => hy⟩
  choose f hf using extend
  let c (t : ℕ) : X := Nat.rec (motive := fun _ => X) first (fun _ x => f x) t
  have step (t : ℕ) (ht : ¬last (c t)) : inc (c t) = out (c (t+1)) := hf _ ht
  have hit : ∃ t, last (c t) := by
    by_contra! h
    have big (t : ℕ) : t ≤ rank (c t) := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih => exact Nat.succ_le_of_lt (ih.trans_lt (grow _ _ (step t (h t))))
    exact (Nat.not_succ_le_self M) ((big (M+1)).trans (bound _))
  let n := Nat.find hit
  have hn : last (c n) := Nat.find_spec hit
  have hs (t) (ht : t < n) := step t (Nat.find_min hit ht)
  have mono (r t : ℕ) (hrt : r < t) (ht : t ≤ n) : rank (c r) < rank (c t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have h := grow _ _ (hs t (by omega))
      rcases (Nat.le_of_lt_succ hrt).eq_or_lt with rfl | lt
      · exact h
      exact (ih lt (by omega)).trans h
  refine ⟨n,c,rfl,hn,?_,?_,hs⟩
  · intro r hr t ht he
    rcases lt_trichotomy r t with h|h|h
    · exact ((mono r t h ht).ne (congrArg rank he)).elim
    · exact h
    · exact ((mono t r h hr).ne (congrArg rank he.symm)).elim
  · have all (m : ℕ) (x : X) (hx : rank x ≤ m) : ∃ t ≤ n, c t = x := by
      induction m generalizing x with
      | zero =>
        by_cases he : x = first
        · exact ⟨0,Nat.zero_le _,he.symm⟩
        obtain ⟨y,hy⟩ := pred x he
        have := grow _ _ hy
        omega
      | succ m ih =>
        by_cases he : x = first
        · exact ⟨0,Nat.zero_le _,he.symm⟩
        obtain ⟨y,hy⟩ := pred x he
        have := grow _ _ hy
        obtain ⟨t,ht,rfl⟩ := ih y (by omega)
        have lt := lt_of_le_of_ne ht (fun h => endpt _ hn x (h ▸ hy))
        exact ⟨t+1,lt,ho ((hs t lt).symm.trans hy)⟩
    exact fun x => all M x (bound x)

private theorem find_dart (i : Fin (R.n+1)) (k m : ℕ)
    (h : (k,m) ∈ Gap.darts (G i).faces) :
    ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.slot x d = k ∧ G.slot x (d+1) = m := by
  have aux (L : List Gap.Face) (hl : (k,m) ∈ Gap.darts L) :
      ∃ q ∈ L, (k,m) ∈ Gap.darts [q] := by
    induction L with
    | nil => simp [Gap.darts] at hl
    | cons q L ih =>
      rw [show Gap.darts (q::L) = Gap.darts [q] ++ Gap.darts L from rfl,
        List.mem_append] at hl
      rcases hl with hh|hh
      · exact ⟨q,List.mem_cons_self,hh⟩
      obtain ⟨r,hr,he⟩ := ih hh
      exact ⟨r,List.mem_cons_of_mem _ hr,he⟩
  obtain ⟨q,hq,he⟩ := aux _ h
  obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hq
  simp only [Gap.darts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with he|he|he
  · exact ⟨⟨i,n⟩,0,rfl,he.1.symm,he.2.symm⟩
  · exact ⟨⟨i,n⟩,1,rfl,he.1.symm,he.2.symm⟩
  · exact ⟨⟨i,n⟩,2,rfl,he.1.symm,he.2.symm⟩

private theorem slot_injective (x : G.Index) : Function.Injective (G.slot x) := by
  have h := (G x.1).triangles (G.face x) (List.get_mem _ x.2)
  intro d e hd
  fin_cases d <;> fin_cases e <;> first | rfl | simp [slot] at hd; omega

private def rankRay (m k s : ℕ) := if k < s then s else s + m + 1

private theorem rank_lt (x : G.Index) (d : Fin 3) :
    rankRay (G x.1).last (G.slot x d) (G.slot x (d+1)) <
    rankRay (G x.1).last (G.slot x d) (G.slot x (d+2)) := by
  have h := (G x.1).triangles (G.face x) (List.get_mem _ x.2)
  have aux (k u v m : ℕ) (ht : (k < u ∧ u < v ∧ v ≤ m) ∨
      (v < k ∧ k < u ∧ u ≤ m) ∨ (u < v ∧ v < k ∧ k ≤ m)) :
      rankRay m k u < rankRay m k v := by
    unfold rankRay
    split_ifs <;> omega
  apply aux
  fin_cases d
  · exact .inl ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  · exact .inr (.inl ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩)
  · exact .inr (.inr ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩)

private theorem rot (d : Fin 3) : d+2+1 = d ∧ d+1+2 = d := by
  revert d
  decide

/-- Two occurrences of a perimeter dart starting at the same slot coincide. -/
theorem first_dart {x y : G.Index} {d e : Fin 3} (hi : x.1 = y.1)
    (hk : G.slot x d = G.slot y e)
    (hx : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1)))
    (hy : Gap.Border 0 (G y.1).last (G.slot y e) (G.slot y (e+1))) :
    (x,d) = (y,e) := by
  rw [hi] at hx
  unfold Gap.Border at hx hy
  have he := G.same_index (d := d) (e := e) hi hk (by omega)
  subst y
  rw [G.slot_injective x hk]

/-- Two occurrences of a perimeter dart ending at the same slot coincide. -/
theorem last_dart {x y : G.Index} {d e : Fin 3} (hi : x.1 = y.1)
    (hk : G.slot x (d+1) = G.slot y (e+1))
    (hx : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1)))
    (hy : Gap.Border 0 (G y.1).last (G.slot y e) (G.slot y (e+1))) :
    (x,d+1) = (y,e+1) := by
  rw [hi] at hx
  unfold Gap.Border at hx hy
  have he := G.same_index (d := d) (e := e) hi (by omega) hk
  subst y
  rw [G.slot_injective x hk]

/-- Cyclic triangle order inside a single gap. The slot numbers are
retained throughout, even if the development identifies several marks. -/
theorem slot_order (i : Fin (R.n + 1)) (k : ℕ) (hk : k ≤ (G i).last) :
    Nonempty (G.SlotOrder i k) := by
  let X := {q : G.Index × Fin 3 // q.1.1 = i ∧ G.slot q.1 q.2 = k}
  let out (x : X) := G.slot x.val.1 (x.val.2+1)
  let inc (x : X) := G.slot x.val.1 (x.val.2+2)
  let r (x : X) := rankRay (G i).last k (out x)
  let last (x : X) := Gap.Border 0 (G i).last (inc x) k
  have hasOut (x : X) : (k,out x) ∈ Gap.darts (G i).faces := by
    have h := G.dart x.val.1 x.val.2
    rw [x.property.1,x.property.2] at h
    exact h
  have hasInc (x : X) : (inc x,k) ∈ Gap.darts (G i).faces := by
    have h := G.dart x.val.1 (x.val.2+2)
    rw [(rot _).1,x.property.1,x.property.2] at h
    exact h
  have hitOut (m : ℕ) (hm : (k,m) ∈ Gap.darts (G i).faces) : ∃ x : X, out x = m := by
    obtain ⟨v,d,hv,hd,he⟩ := G.find_dart i k m hm
    exact ⟨⟨(v,d),hv,hd⟩,he⟩
  have hb : ∃ m, Gap.Border 0 (G i).last k m := by
    rcases hk.eq_or_lt with he|hlt
    · exact ⟨0,.inr ⟨he,rfl⟩⟩
    exact ⟨k+1,.inl ⟨Nat.zero_le _,rfl,hlt⟩⟩
  obtain ⟨m,hm⟩ := hb
  obtain ⟨z,hz⟩ := hitOut m (((G i).incidence.2 _ _).mpr hm).1
  have first : Gap.Border 0 (G i).last k (out z) := hz.symm ▸ hm
  have inject : Function.Injective out := by
    rintro ⟨⟨v,d⟩,hi,hd⟩ ⟨⟨w,e⟩,hj,he⟩ eq
    have hv : v = w := G.same_index (d := d) (e := e) (hi.trans hj.symm)
      (hd.trans he.symm) eq
    subst w
    have hde : d = e := G.slot_injective v (hd.trans he.symm)
    subst e
    rfl
  have grow (x y : X) (h : inc x = out y) : r x < r y := by
    unfold r
    rw [← h]
    have lt := G.rank_lt x.val.1 x.val.2
    rw [x.property.1,x.property.2] at lt
    exact lt
  have bound (x : X) : r x ≤ 2*(G i).last + 1 := by
    have le := ((G i).ears.limits _ _ (hasOut x)).2.2.2.1
    unfold r rankRay
    split <;> omega
  have succ (x : X) (h : ¬last x) : ∃ y : X, inc x = out y := by
    have hr : (k,inc x) ∈ Gap.darts (G i).faces := by
      by_contra hn
      exact h (((G i).incidence.2 _ _).mp ⟨hasInc x,hn⟩)
    obtain ⟨y,hy⟩ := hitOut _ hr
    exact ⟨y,hy.symm⟩
  have pred (y : X) (h : y ≠ z) : ∃ x : X, inc x = out y := by
    have hr : (out y,k) ∈ Gap.darts (G i).faces := by
      by_contra hn
      have hy := ((G i).incidence.2 _ _).mp ⟨hasOut y,hn⟩
      unfold Gap.Border at hy first
      exact h (inject (by omega))
    obtain ⟨v,d,hv,hd,he⟩ := G.find_dart i _ _ hr
    refine ⟨⟨(v,d+1),hv,he⟩,?_⟩
    change G.slot v (d+1+2) = out y
    rwa [(rot _).2]
  have endpt (x : X) (hx : last x) (y : X) (he : inc x = out y) : False := by
    apply (((G i).incidence.2 _ _).mpr hx).2
    rw [he]
    exact hasOut y
  obtain ⟨n,c,h₀,hn,hi,hc,hs⟩ := chain out inc r _ z last inject grow bound succ pred endpt
  refine ⟨⟨n, fun t => (c t).val, fun t _ => (c t).property.1, fun t _ => (c t).property.2,
    ?_, hn, fun s h t h' e => hi s h t h' (Subtype.ext e), ?_, ?_⟩⟩
  · rw [h₀]
    exact first
  · intro v d hv hd
    obtain ⟨t,ht,he⟩ := hc ⟨(v,d),hv,hd⟩
    exact ⟨t,ht,congrArg Subtype.val he⟩
  · intro t ht
    let x := c t
    let y := c (t+1)
    have hgap := x.property.1.trans y.property.1.symm
    have h₁ : G.slot x.val.1 (x.val.2+2) = G.slot y.val.1 (y.val.2+1) := hs t ht
    have h₂ : G.slot x.val.1 (x.val.2+2+1) = G.slot y.val.1 y.val.2 := by
      rw [(rot _).1,x.property.2,y.property.2]
    refine ⟨?_,?_,.inl ⟨hgap,h₁,h₂⟩⟩
    · unfold site
      rw [hgap,h₁]
    · unfold site
      rw [hgap,h₂]

theorem exists_slot (i : Fin (R.n + 1)) (k : ℕ) (hk : k ≤ (G i).last) :
    ∃ u, G.Slot i k u := by
  obtain ⟨L⟩ := G.slot_order i k hk
  exact ⟨_,(L.c 0).1,(L.c 0).2,L.gap 0 (Nat.zero_le _),L.slot 0 (Nat.zero_le _),rfl⟩

theorem slot_agree {i k u v} (hu : G.Slot i k u) (hv : G.Slot i k v) : u = v := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := hu
  obtain ⟨y,e,hy,he,rfl⟩ := hv
  obtain ⟨L⟩ := G.slot_order _ _ (G.slot_le x d)
  have corners (t : ℕ) (ht : t ≤ L.n) :
      G.corner (L.c t).1 (L.c t).2 = G.corner (L.c 0).1 (L.c 0).2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := G.matched_corner (G.reverse (L.step t ht))
      rw [(rot _).1] at h
      exact h.trans (ih (Nat.le_of_succ_le ht))
  obtain ⟨s,hs,es⟩ := L.cover x d rfl rfl
  obtain ⟨t,ht,et⟩ := L.cover y e hy he
  have eq := (corners s hs).trans (corners t ht).symm
  rw [es,et] at eq
  exact eq

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.slot_order
#print axioms GilbertPollak.Plane.Plans.exists_slot
#print axioms GilbertPollak.Plane.Plans.slot_agree
