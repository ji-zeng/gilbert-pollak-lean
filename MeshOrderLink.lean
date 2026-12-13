import MeshOrder
import MeshDarts

/-! Ordered boundary fans after identification of the banks. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)
variable {i j : Fin (R.n + 1)} {k m : ℕ} {u : G.Point} {x y : G.Index} {d e : Fin 3}

private theorem turn (d : Fin 3) : d+2+1 = d := by
  revert d
  decide

private theorem first_pos (i : Fin (R.n+1)) :
    (G i).pos (G i).C.inner.length = R.p i := by
  have he := (G i).C.stop
  rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at he
  have h := (G i).slots.2.2 _ _ he
  rwa [Nat.add_sub_cancel] at h

private theorem bank_leaf (h : G.bankSlot i k) (hm : (G i).pos k ∈ insert a P) :
    k = (G i).last ∨ k = (G i).C.inner.length := by
  rcases h with he|hl
  · exact .inl he
  rcases hl.eq_or_lt with he|lt
  · exact .inr he
  let L := (G i).C.first :: (G i).C.inner
  have hk : k < L.length := by simpa [L] using Nat.lt_succ_of_lt lt
  have ht : k < L.dropLast.length := by simpa [L] using lt
  have eq : (G i).pos k = L[k] := by
    simpa only [zero_add] using (G i).slots.2.1 k L[k] (getElem?_pos L k hk)
  have mem : L[k] ∈ L.dropLast := by
    simpa only [List.getElem_dropLast] using List.getElem_mem (l := L.dropLast) ht
  rw [eq] at hm
  exact ((G i).C.junctions _ mem hm).elim

private theorem next_inj {i j : Fin (R.n+1)}
    (he : R.p (Network.nextMark R.n i) = R.p (Network.nextMark R.n j)) (ha : a ∉ P) :
    i = j := by
  have bound (x : Fin (R.n+1)) : Network.nextMark R.n x ≤ R.n := by
    unfold Network.nextMark
    split <;> omega
  have hn := R.sites_distinct ha ⟨Nat.zero_le _,bound i⟩ ⟨Nat.zero_le _,bound j⟩ he
  unfold Network.nextMark at hn
  apply Fin.ext
  split_ifs at hn <;> omega

/-- A corner at a boundary mark lies in one of the gaps containing
its incoming and outgoing perimeter darts. -/
private theorem corner_gaps (ha : a ∉ P) (reg : G.Regular)
    (hx : G.outside x d) (hy : G.outside y e)
    (hxu : G.corner x d = u) (hyu : G.corner y (e+1) = u)
    (v : G.Index) (w : Fin 3) (hz : G.corner v w = u) :
    v.1 = x.1 ∨ v.1 = y.1 := by
  by_cases hvx : v.1 = x.1
  · exact .inl hvx
  by_cases hvy : v.1 = y.1
  · exact .inr hvy
  have s₁ := G.at_slot x d
  have s₂ := G.at_slot y (e+1)
  have s₃ := G.at_slot v w
  rw [hxu] at s₁
  rw [hyu] at s₂
  rw [hz] at s₃
  have h₁ := reg.separate (Ne.symm hvx) s₁ s₃
  have h₂ := reg.separate (Ne.symm hvy) s₂ s₃
  have h₃ := reg.separate hvx s₃ s₁
  have hm := (G.outside_terminals hx).1
  have ex : G.slot x d = (G x.1).C.inner.length := by
    unfold bankSlot at h₁
    unfold outside at hx
    omega
  have ey : G.slot y (e+1) = (G y.1).last := by
    unfold bankSlot at h₂
    unfold outside at hy
    omega
  have mem : (G v.1).pos (G.slot v w) ∈ insert a P := by
    rw [← G.slot_pos s₃, G.slot_pos s₁]
    exact hm
  rcases G.bank_leaf h₃ mem with hlast|hfirst
  · have eq := (G.slot_pos s₃).symm.trans (G.slot_pos s₂)
    rw [hlast,ey] at eq
    exact .inr (next_inj ((G v.1).slots.first.1.symm.trans (eq.trans (G y.1).slots.first.1)) ha)
  · have eq := (G.slot_pos s₃).symm.trans (G.slot_pos s₁)
    rw [hfirst,ex,G.first_pos,G.first_pos] at eq
    exact .inl (Fin.ext (R.sites_distinct ha ⟨Nat.zero_le _,Nat.le_of_lt_succ v.1.isLt⟩
      ⟨Nat.zero_le _,Nat.le_of_lt_succ x.1.isLt⟩ eq))

private theorem slot_corner (L : G.SlotOrder i k) (s : G.Slot i k u) (t : ℕ) (ht : t ≤ L.n) :
    G.corner (L.c t).1 (L.c t).2 = u :=
  G.slot_agree ⟨_,_,L.gap t ht,L.slot t ht,rfl⟩ s

private theorem slot_cover (L : G.SlotOrder i k) (reg : G.Regular) (s : G.Slot i k u)
    (hi : x.1 = i) (hx : G.corner x d = u) : ∃ t ≤ L.n, L.c t = (x,d) :=
  L.cover x d hi (reg.unique ⟨x,d,hi,rfl,hx⟩ s)

private theorem slot_first (L : G.SlotOrder i k) (hi : x.1 = i) (hd : G.slot x d = k)
    (hx : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1))) : L.c 0 = (x,d) := by
  have hg := L.gap 0 (Nat.zero_le _)
  have hs := L.slot 0 (Nat.zero_le _)
  exact G.first_dart (d := (L.c 0).2) (e := d) (hg.trans hi.symm) (hs.trans hd.symm)
    (by rw [hg,hs]; exact L.first) hx

private theorem slot_last (L : G.SlotOrder i k) (hi : y.1 = i) (he : G.slot y (e+1) = k)
    (hy : Gap.Border 0 (G y.1).last (G.slot y e) (G.slot y (e+1))) : L.c L.n = (y,e+1) := by
  have hg := L.gap L.n le_rfl
  have hs := L.slot L.n le_rfl
  have eq := G.last_dart (d := (L.c L.n).2+2) (e := e) (hg.trans hi.symm)
    (by rw [turn,hs,he]) (by rw [turn,hg,hs]; exact L.last) hy
  rw [turn] at eq
  exact eq

/-- The last incoming ray of the first fan is paired to the first
outgoing ray of the second fan. The matching is at the level of darts. -/
private theorem bridge (reg : G.Regular) (hp : G.bankPairs)
    (L : G.SlotOrder i k) (M : G.SlotOrder j m) (hk : k ≤ (G i).C.inner.length)
    (s : G.Slot i k u) (t : G.Slot j m u)
    (cover : ∀ v w, G.corner v w = u → v.1 = i ∨ v.1 = j) :
    G.Match (L.c L.n).1 (M.c 0).1 ((L.c L.n).2+2) (M.c 0).2 := by
  let z := L.c L.n
  have hg : z.1.1 = i := L.gap L.n le_rfl
  have hs : G.slot z.1 z.2 = k := L.slot L.n le_rfl
  have hb : G.bank z.1 (z.2+2) := by
    unfold bank
    rw [turn,hg,hs]
    have hl : Gap.Border 0 (G i).last (G.slot z.1 (z.2+2)) k := L.last
    unfold Gap.Border at hl
    omega
  obtain ⟨j',hj',⟨v,w,hv,hm⟩,_⟩ := hp z.1 (z.2+2) hb
  have ne : v.1 ≠ z.1.1 := hv ▸ hj'
  have hvb := (hm.2.2.resolve_left (fun h => ne h.1.symm)).2.2
  have hvu := G.matched_corner (G.reverse hm)
  rw [turn] at hvu
  have eq := hvu.trans (G.slot_corner L s L.n le_rfl)
  have hj := (cover v w eq).resolve_left (fun h => ne (h.trans hg.symm))
  have hs' := reg.unique (show G.Slot j (G.slot v w) u from ⟨v,w,hj,rfl,eq⟩) t
  have border : Gap.Border 0 (G v.1).last (G.slot v w) (G.slot v (w+1)) := by
    rcases hvb with ha|⟨hlt,he⟩
    · exact .inr ha
    exact .inl ⟨Nat.zero_le _,he,G.slot_le _ _⟩
  rw [G.slot_first M hj hs' border]
  exact hm

private theorem two_fans (reg : G.Regular)
    (L : G.SlotOrder i k) (M : G.SlotOrder j m) (hne : i ≠ j)
    (s : G.Slot i k u) (t : G.Slot j m u)
    (cover : ∀ v w, G.corner v w = u → v.1 = i ∨ v.1 = j)
    (hfirst : L.c 0 = (x,d)) (hlast : M.c M.n = (y,e+1))
    (hstep : G.Match (L.c L.n).1 (M.c 0).1 ((L.c L.n).2+2) (M.c 0).2) :
    Nonempty (G.OrderLink x y d e u) := by
  let c (r : ℕ) := if r ≤ L.n then L.c r else M.c (r - (L.n+1))
  have lo (r : ℕ) (h : r ≤ L.n) : c r = L.c r := ite_eq_left h
  have hi (r : ℕ) (h : L.n < r) : c r = M.c (r - (L.n+1)) := ite_eq_right (not_le.mpr h)
  have diff (r q : ℕ) (hr : r ≤ L.n) (hq : q ≤ M.n) (h : L.c r = M.c q) : False := by
    have hg := L.gap r hr
    rw [h,M.gap q hq] at hg
    exact hne hg.symm
  refine ⟨⟨L.n+1+M.n,c,(lo 0 (Nat.zero_le _)).trans hfirst,?_,?_,?_,?_,?_⟩⟩
  · rw [hi (L.n+1+M.n) (by omega),Nat.add_sub_cancel_left]
    exact hlast
  · intro r hr
    rcases le_or_gt r L.n with h|h
    · rw [lo r h]
      exact G.slot_corner L s r h
    · rw [hi r h]
      exact G.slot_corner M t _ (by omega)
  · intro r hr q hq he
    rcases le_or_gt r L.n with ar|ar <;> rcases le_or_gt q L.n with aq|aq
    · rw [lo r ar,lo q aq] at he
      exact L.inj r ar q aq he
    · rw [lo r ar,hi q aq] at he
      exact (diff r _ ar (by omega) he).elim
    · rw [hi r ar,lo q aq] at he
      exact (diff q _ aq (by omega) he.symm).elim
    · rw [hi r ar,hi q aq] at he
      have h := M.inj (r - (L.n+1)) (by omega) (q - (L.n+1)) (by omega) he
      omega
  · intro v w hw
    rcases cover v w hw with hv|hv
    · obtain ⟨r,hr,he⟩ := G.slot_cover L reg s hv hw
      exact ⟨r,by omega,(lo r hr).trans he⟩
    · obtain ⟨r,hr,he⟩ := G.slot_cover M reg t hv hw
      exact ⟨L.n+1+r,by omega,by rw [hi (L.n+1+r) (by omega),Nat.add_sub_cancel_left,he]⟩
  · intro r hr
    rcases lt_trichotomy r L.n with h|h|h
    · rw [lo r h.le,lo (r+1) h]
      exact L.step r h
    · rw [h,lo _ le_rfl,hi (L.n+1) (by omega),Nat.sub_self]
      exact hstep
    · rw [hi r h,hi (r+1) (by omega),
        show r+1-(L.n+1) = r-(L.n+1)+1 by omega]
      exact M.step _ (by omega)

/-- At an extra mark the entire link is one numbered fan. At an original
leaf, concatenate the two numbered fans along the paired bank edge. -/
theorem order_link (ha : a ∉ P) (reg : G.Regular) (hp : G.bankPairs)
    (x y : G.Index) (d e : Fin 3) (u : G.Point)
    (hx : G.outside x d) (hy : G.outside y e)
    (hxu : G.corner x d = u) (hyu : G.corner y (e+1) = u) :
    Nonempty (G.OrderLink x y d e u) := by
  have cover := G.corner_gaps ha reg hx hy hxu hyu
  have s : G.Slot x.1 (G.slot x d) u := ⟨x,d,rfl,rfl,hxu⟩
  have t : G.Slot y.1 (G.slot y (e+1)) u := ⟨y,e+1,rfl,rfl,hyu⟩
  obtain ⟨L⟩ := G.slot_order x.1 _ (G.slot_le x d)
  have f : L.c 0 = (x,d) := G.slot_first L rfl rfl (.inl ⟨Nat.zero_le _,hx.2⟩)
  by_cases h : x.1 = y.1
  · have same := reg.unique (show G.Slot x.1 (G.slot y (e+1)) u from h.symm ▸ t) s
    have g : L.c L.n = (y,e+1) :=
      G.slot_last L h.symm same (.inl ⟨Nat.zero_le _,hy.2⟩)
    refine ⟨⟨L.n,L.c,f,g,G.slot_corner L s,L.inj,?_,L.step⟩⟩
    intro v w hw
    exact G.slot_cover L reg s ((cover v w hw).elim id (fun e => e.trans h.symm)) hw
  obtain ⟨M⟩ := G.slot_order y.1 _ (G.slot_le y (e+1))
  have g : M.c M.n = (y,e+1) := G.slot_last M rfl rfl (.inl ⟨Nat.zero_le _,hy.2⟩)
  have hk : G.slot x d ≤ (G x.1).C.inner.length := by
    have h₁ := reg.separate h s t
    unfold bankSlot at h₁
    unfold outside at hx
    omega
  exact G.two_fans reg L M h s t cover f g (G.bridge reg hp L M hk s t cover)

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.order_link
