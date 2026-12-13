import MeshDarts

/-!
Boundary of the glued mesh. An exposed side is indexed by its starting
mark. Its label and position in the walk are read from the unique outgoing
exterior dart. Equal developed coordinates do not identify extra marks.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

/-- Boundary data together with the exact correspondence to exposed darts. -/
structure Rim where
  M : Finset G.Point
  boundary : ∀ i ∈ M, ¬ G.inside i
  terminal : ∀ i ∈ M, G.sheets.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, G.sheets.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, G.sheets.Edge (start w) (stop w)
  out : ∀ w z, z ∈ (side w).pts → ¬ G.inside z
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ G.inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, G.gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  side_spec : ∀ w, ∃ (x : G.Index) (d : Fin 3), G.outside x d ∧
    G.corner x d = (start w).val ∧ G.corner x (d+1) = (stop w).val ∧
    (side w).pts = {z | G.OpenSide x d z} ∧ label w = x.1.val
  covers : ∀ x d, G.outside x d → ∃ w, G.corner x d = (start w).val ∧
    G.corner x (d+1) = (stop w).val ∧ (side w).pts = {z | G.OpenSide x d z} ∧ label w = x.1.val
  marked : ∀ m : ↥M, ∃ i k, (G i).C.inner.length ≤ k ∧ k < (G i).last ∧ G.Slot i k m.val
  original_slot : ∀ i : Fin (R.n + 1), G.Slot i (G i).C.inner.length (original i.val).val

private theorem rim_first (i : Fin (R.n+1)) :
    (G i).pos (G i).C.inner.length = R.p i := by
  have he := (G i).C.stop
  rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at he
  have h := (G i).slots.2.2 _ _ he
  rwa [Nat.add_sub_cancel] at h

private theorem rim_room (i : Fin (R.n+1)) :
    (G i).C.inner.length < (G i).last := by
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (G i).C.nonempty)

private theorem rim_next (n i : ℕ) : Network.nextMark n i ≤ n := by
  unfold Network.nextMark
  split <;> omega

private theorem rim_dart_ne (x : G.Index) (d : Fin 3) : G.site x d ≠ G.site x (d+1) := by
  intro he
  have h := G.cyclic x d
  rw [he] at h
  simp [Gap.area, wedge] at h

private theorem rim_site_inj (x : G.Index) : Function.Injective (G.site x) := by
  intro d e h
  have h₀ : ∀ d e : Fin 3, d = e ∨ e = d+1 ∨ d = e+1 := by decide
  rcases h₀ d e with h' | rfl | rfl
  · exact h'
  · exact (G.rim_dart_ne _ _ h).elim
  · exact (G.rim_dart_ne _ _ h.symm).elim

/-- Construct the edge in its designated triangle. This specifies which
lift is used even if a segment occurs elsewhere in the development. -/
private theorem rim_edge (x : G.Index) (d : Fin 3) (z w : G.Point)
    (hz : G.corner x d = z) (hw : G.corner x (d+1) = w) :
    ∃ L : G.sheets.Edge z w, L.pts = {u | G.OpenSide x d u} := by
  subst z w
  have H (t : ℝ) : ∃ v ∈ G.seams.part x, t ∈ Set.Icc (0 : ℝ) 1 →
      G.seams.pos v = G.site x d + t • (G.site x (d+1) - G.site x d) := by
    by_cases h : t ∈ Set.Icc (0 : ℝ) 1
    · have h' : G.site x d + t • (G.site x (d+1) - G.site x d) ∈ G.triangle x := by
        apply G.side_sub x d
        rw [segment_eq_image']
        exact ⟨t,h,rfl⟩
      rw [← G.tile_image] at h'
      obtain ⟨u,hu,he⟩ := h'
      exact ⟨u,hu,fun _ => he⟩
    · exact ⟨_,G.corner_mem x d,fun ht => (h ht).elim⟩
  choose f hf he using H
  have h₀ : f 0 = G.corner x d := by
    apply G.seams.injective x (hf 0) (G.corner_mem _ _)
    rw [he 0 ⟨le_rfl,zero_le_one⟩,zero_smul,add_zero,G.corner_pos]
  have h₁ : f 1 = G.corner x (d+1) := by
    apply G.seams.injective x (hf 1) (G.corner_mem _ _)
    rw [he 1 ⟨zero_le_one,le_rfl⟩,one_smul,add_sub_cancel,G.corner_pos]
  refine ⟨⟨f,h₀,h₁,⟨_,Set.mem_range_self x,fun t _ => hf t⟩,he⟩,?_⟩
  ext u
  change u ∈ f '' Set.Ioo 0 1 ↔ G.OpenSide x d u
  rw [OpenSide,openSegment_eq_image']
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨hf t,t,ht,(he t (Set.Ioo_subset_Icc_self ht)).symm⟩
  · rintro ⟨hu,t,ht,he'⟩
    exact ⟨t,ht,G.seams.injective x (hf t) hu ((he t (Set.Ioo_subset_Icc_self ht)).trans he')⟩

private def rimMarks : Finset G.Point :=
  (univ.filter fun q : G.Index × Fin 3 => G.outside q.1 q.2).image fun q => G.corner q.1 q.2

private abbrev Mark := ↥G.rimMarks

private theorem rim_mem (u : G.Point) : u ∈ G.rimMarks ↔
    ∃ q : G.Index × Fin 3, G.outside q.1 q.2 ∧ G.corner q.1 q.2 = u := by
  simp only [rimMarks,mem_image,mem_filter,mem_univ,true_and]

private def rimDart (w : G.Mark) : G.Index × Fin 3 := ((G.rim_mem w).mp w.property).choose

private theorem rim_out (w : G.Mark) : G.outside (G.rimDart w).1 (G.rimDart w).2 :=
  ((G.rim_mem w).mp w.property).choose_spec.1

private theorem rim_start (w : G.Mark) : G.corner (G.rimDart w).1 (G.rimDart w).2 = w.val :=
  ((G.rim_mem w).mp w.property).choose_spec.2

private theorem rim_unmarked {x : G.Index} {d : Fin 3} (ho : G.outside x d)
    {z : G.Point} (hz : G.OpenSide x d z) : z ∉ G.rimMarks := by
  intro hm
  obtain ⟨⟨y,e⟩,_,he⟩ := (G.rim_mem z).mp hm
  change G.corner y e = z at he
  subst z
  have he := G.exposed_single ho hz.1 hz.2 (G.corner_mem y e)
  subst y
  have hw := hz.2
  rw [G.corner_pos] at hw
  have h₁ := G.side_index (e := e) hw (left_mem_segment ℝ _ _)
  have h₂ := G.side_index (e := e+2) hw (by
    rw [show e+2+1 = e from (by decide : ∀ i : Fin 3, i+2+1 = i) e]
    exact right_mem_segment ℝ _ _)
  exact (by decide : ∀ i : Fin 3, i+2 ≠ i) e (h₂.trans h₁.symm)

private def rimGap (w : G.Mark) : Fin (R.n + 1) := (G.rimDart w).1.1

private def rimKey (w : G.Mark) : ℕ := G.slot (G.rimDart w).1 (G.rimDart w).2

private theorem rim_limits (w : G.Mark) :
    (G (G.rimGap w)).C.inner.length ≤ G.rimKey w ∧ G.rimKey w < (G (G.rimGap w)).last := by
  have ho := G.rim_out w
  have hl := ho.2.2
  rw [ho.2.1] at hl
  exact ⟨ho.1,hl⟩

private theorem rim_slot (w : G.Mark) : G.Slot (G.rimGap w) (G.rimKey w) w.val :=
  ⟨_,_,rfl,rfl,G.rim_start w⟩

private theorem rim_exists (i : Fin (R.n+1)) (k : ℕ)
    (hk : (G i).C.inner.length ≤ k) (hl : k < (G i).last) :
    ∃ w : G.Mark, G.Slot i k w.val := by
  have hb : Gap.Border 0 (G i).last k (k+1) := .inl ⟨Nat.zero_le _,rfl,hl⟩
  obtain ⟨x,d,hx,he,hf⟩ := G.dart_exists i k (k+1) (((G i).incidence.2 _ _).mpr hb).1
  have ho : G.outside x d := by
    rw [outside,hx,he,hf]
    exact ⟨hk,rfl,hl⟩
  exact ⟨⟨G.corner x d,(G.rim_mem _).mpr ⟨(x,d),ho,rfl⟩⟩,x,d,hx,he,rfl⟩

private def rimOriginal (i : ℕ) : G.Mark :=
  let j : Fin (R.n+1) := ⟨min i R.n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  (G.rim_exists j _ le_rfl (G.rim_room j)).choose

private theorem rim_orig_slot (i : Fin (R.n+1)) :
    G.Slot i (G i).C.inner.length (G.rimOriginal i.val).val := by
  let j : Fin (R.n+1) := ⟨min i.val R.n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have e : j = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have he := (G.rim_exists j _ le_rfl (G.rim_room j)).choose_spec
  change G.Slot j (G j).C.inner.length (G.rimOriginal i.val).val at he
  rwa [e] at he

private theorem rim_last (r : G.Regular) (i : Fin (R.n+1)) :
    G.Slot i (G i).last (G.rimOriginal (Network.nextMark R.n i)).val := by
  let j : Fin (R.n+1) := ⟨Network.nextMark R.n i, Nat.lt_succ_of_le (rim_next _ _)⟩
  obtain ⟨u,hu⟩ := r.exists_slot i (G i).last le_rfl
  have he := r.across hu (G.rim_orig_slot j) (.inl rfl) (.inr le_rfl)
    (show (G i).pos (G i).last = (G j).pos (G j).C.inner.length by
      rw [G.rim_first j]
      exact (G i).slots.first.1)
  rw [he] at hu
  exact hu

private theorem rim_in (r : G.Regular) {i : Fin (R.n+1)} {k : ℕ} {u : G.Point}
    (hs : G.Slot i k u) (hk : (G i).C.inner.length ≤ k) (hl : k ≤ (G i).last) :
    u ∈ G.rimMarks := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [r.agree hs (G.rim_last r i)]
    exact Subtype.property _
  · obtain ⟨w,hw⟩ := G.rim_exists i k hk hl
    rw [r.agree hs hw]
    exact w.property

private theorem rim_end_mem (r : G.Regular) {x : G.Index} {d : Fin 3} (ho : G.outside x d) :
    G.corner x (d+1) ∈ G.rimMarks :=
  G.rim_in r (G.at_slot _ _) (by rw [ho.2.1]; exact ho.1.trans (Nat.le_succ _)) ho.2.2

private def rimEnd (r : G.Regular) (w : G.Mark) : G.Mark :=
  ⟨G.corner (G.rimDart w).1 ((G.rimDart w).2+1),G.rim_end_mem r (G.rim_out w)⟩

private theorem rim_end_slot (r : G.Regular) (w : G.Mark) :
    G.Slot (G.rimGap w) (G.rimKey w + 1) (G.rimEnd r w).val :=
  ⟨_,_,rfl,(G.rim_out w).2.1,rfl⟩

/-- In the half-open numbering, only the first slot can belong to
another gap. Its developed position then determines the original label. -/
private theorem rim_key_eq (ha : a ∉ P) (r : G.Regular) {i : Fin (R.n+1)} {k : ℕ}
    (w : G.Mark) (hw : G.Slot i k w.val) (hk : (G i).C.inner.length ≤ k)
    (hl : k < (G i).last) : G.rimGap w = i ∧ G.rimKey w = k := by
  have hw' := G.rim_slot w
  by_cases he : G.rimGap w = i
  · rw [he] at hw'
    exact ⟨he,r.unique hw' hw⟩
  obtain ⟨h₁,h₂⟩ := G.rim_limits w
  have h₃ := r.separate he hw' hw
  have h₄ := r.separate (Ne.symm he) hw hw'
  unfold bankSlot at h₃ h₄
  have eq := (G.slot_pos hw').symm.trans (G.slot_pos hw)
  rw [show G.rimKey w = (G (G.rimGap w)).C.inner.length by omega,
    show k = (G i).C.inner.length by omega, G.rim_first, G.rim_first] at eq
  exact (he (Fin.ext (R.sites_distinct ha ⟨Nat.zero_le _,Nat.le_of_lt_succ (G.rimGap w).isLt⟩
    ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩ eq))).elim

private theorem rim_dart_eq (ha : a ∉ P) (r : G.Regular) {x : G.Index} {d : Fin 3}
    (ho : G.outside x d) (w : G.Mark) (hw : G.corner x d = w.val) : G.rimDart w = (x,d) := by
  obtain ⟨hi,hk⟩ := G.rim_key_eq ha r w (show G.Slot x.1 (G.slot x d) w.val from
    ⟨x,d,rfl,rfl,hw⟩) ho.1 (by have h := ho.2.2; rw [ho.2.1] at h; exact h)
  have hx : (G.rimDart w).1 = x :=
    G.same_index (d := (G.rimDart w).2) (e := d) hi hk
      ((G.rim_out w).2.1.trans ((congrArg (· + 1) hk).trans ho.2.1.symm))
  have he := (G.rim_start w).trans hw.symm
  rw [hx] at he
  exact Prod.ext hx (G.rim_site_inj x (congrArg G.seams.pos he))

/-- Reading a mark as an endpoint instead uses the opposite half-open
convention. The final slot is the first slot of the next label. -/
private theorem rim_end_inj (ha : a ∉ P) (r : G.Regular) :
    Function.Injective (G.rimEnd r) := by
  intro w v eq
  have hw := G.rim_end_slot r w
  have hv := G.rim_end_slot r v
  rw [eq] at hw
  by_cases hi : G.rimGap w = G.rimGap v
  · rw [hi] at hw
    have hk := Nat.succ.inj (r.unique hw hv)
    have hs := G.rim_slot w
    rw [hi,hk] at hs
    exact Subtype.ext (r.agree hs (G.rim_slot v))
  have hw' := (G.rim_limits w).1
  have hv' := (G.rim_limits v).1
  have h₁ := r.separate hi hw hv
  have h₂ := r.separate (Ne.symm hi) hv hw
  unfold bankSlot at h₁ h₂
  have h := (G.slot_pos hw).symm.trans (G.slot_pos hv)
  rw [show G.rimKey w + 1 = (G (G.rimGap w)).last by omega,
    show G.rimKey v + 1 = (G (G.rimGap v)).last by omega] at h
  have h₃ := (G (G.rimGap w)).slots.first.1.symm.trans
    (h.trans (G (G.rimGap v)).slots.first.1)
  have he := R.sites_distinct ha ⟨Nat.zero_le _,rim_next _ _⟩ ⟨Nat.zero_le _,rim_next _ _⟩ h₃
  apply (hi (Fin.ext ?_)).elim
  unfold Network.nextMark at he
  split_ifs at he <;> omega

private def rimStop (ha : a ∉ P) (r : G.Regular) : G.Mark ≃ G.Mark :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (G.rim_end_inj ha r))

private def rimRest (i : Fin (R.n + 1)) (k : ℕ) : Finset G.Mark :=
  univ.filter fun v => G.rimGap v = i ∧ k ≤ G.rimKey v

private theorem rim_rest_split [DecidableEq G.Mark] (r : G.Regular)
    {i : Fin (R.n+1)} {k : ℕ} (w : G.Mark)
    (hw : G.Slot i k w.val) (hi : G.rimGap w = i) (hk : G.rimKey w = k) :
    G.rimRest i k = insert w (G.rimRest i (k+1)) := by
  ext v
  simp only [rimRest,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨he,hv⟩
    rcases hv.eq_or_lt with h | h
    · left
      have hs := G.rim_slot v
      rw [he,← h] at hs
      exact Subtype.ext (r.agree hs hw)
    · exact .inr ⟨he,h⟩
  · rintro (rfl | ⟨he,h⟩)
    · exact ⟨hi,hk.ge⟩
    · exact ⟨he,Nat.le_of_lt h⟩

private theorem rim_walk_from [δ : DecidableEq G.Mark] (ha : a ∉ P) (r : G.Regular)
    (i : Fin (R.n+1))
    (k : ℕ) (hk : (G i).C.inner.length ≤ k) (hl : k ≤ (G i).last)
    (w : G.Mark) (hw : G.Slot i k w.val) :
    @Walk _ _ (Equiv.refl G.Mark) (G.rimStop ha r) δ
      w (G.rimOriginal (Network.nextMark R.n i)) (G.rimRest i k) := by
  rcases hl.eq_or_lt with he | hlt
  · subst k
    have hn : G.rimRest i (G i).last = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h,h'⟩ := (mem_filter.mp hv).2
      have h₀ := (G.rim_limits v).2
      rw [h] at h₀
      exact h₀.not_ge h'
    have ew : w = G.rimOriginal (Network.nextMark R.n i) :=
      Subtype.ext (r.agree hw (G.rim_last r i))
    rw [hn,ew]
    exact Walk.nil _
  · obtain ⟨hi,he⟩ := G.rim_key_eq ha r w hw hk hlt
    have hs := G.rim_end_slot r w
    rw [hi,he] at hs
    have rest := rim_walk_from ha r i (k+1) (hk.trans (Nat.le_succ _)) hlt (G.rimEnd r w) hs
    have fresh : w ∉ G.rimRest i (k+1) := by
      intro h
      have h' := (mem_filter.mp h).2.2
      omega
    rw [G.rim_rest_split r w hw hi he]
    exact Walk.step w rest fresh
termination_by (G i).last - k
decreasing_by omega

private theorem rim_walk (ha : a ∉ P) (r : G.Regular) (i : ℕ) (hi : i ≤ R.n) :
    @Walk _ _ (Equiv.refl G.Mark) (G.rimStop ha r) (fun u v => Classical.propDecidable (u = v))
      (G.rimOriginal i) (G.rimOriginal (Network.nextMark R.n i))
      (univ.filter fun w => i = (G.rimGap w).val) := by
  let _ : DecidableEq G.Mark := fun u v => Classical.propDecidable (u = v)
  let j : Fin (R.n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hr : G.rimRest j (G j).C.inner.length =
      univ.filter (fun w : G.Mark => i = (G.rimGap w).val) := by
    ext w
    simp only [rimRest,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h,_⟩
      exact (congrArg Fin.val h).symm
    · intro h
      have he : G.rimGap w = j := Fin.ext h.symm
      exact ⟨he,by rw [← he]; exact (G.rim_limits w).1⟩
  rw [← hr]
  exact G.rim_walk_from ha r j _ le_rfl (G.rim_room j).le _ (G.rim_orig_slot j)

private def rimSide (r : G.Regular) (w : G.Mark) :
    G.sheets.Edge w.val (G.rimEnd r w).val :=
  (G.rim_edge _ _ _ (G.rimEnd r w).val (G.rim_start w) rfl).choose

private theorem rim_side (r : G.Regular) (w : G.Mark) :
    (G.rimSide r w).pts = {z | G.OpenSide (G.rimDart w).1 (G.rimDart w).2 z} :=
  (G.rim_edge _ _ _ (G.rimEnd r w).val (G.rim_start w) rfl).choose_spec

private theorem rim_side_mem (r : G.Regular) (w : G.Mark) {z : G.Point}
    (hz : z ∈ (G.rimSide r w).pts) : G.OpenSide (G.rimDart w).1 (G.rimDart w).2 z := by
  rw [G.rim_side] at hz
  exact hz

private theorem rim_covers (ha : a ∉ P) (r : G.Regular) (x : G.Index) (d : Fin 3)
    (ho : G.outside x d) :
    ∃ w : G.Mark, G.corner x d = w.val ∧ G.corner x (d+1) = (G.rimEnd r w).val ∧
      (G.rimSide r w).pts = {z | G.OpenSide x d z} ∧ (G.rimGap w).val = x.1.val := by
  let w : G.Mark := ⟨G.corner x d,(G.rim_mem _).mpr ⟨(x,d),ho,rfl⟩⟩
  have he := G.rim_dart_eq ha r ho w rfl
  refine ⟨w,rfl,?_,?_,?_⟩
  · change G.corner x (d+1) = G.corner (G.rimDart w).1 ((G.rimDart w).2+1)
    rw [he]
  · rw [G.rim_side,he]
  · rw [rimGap,he]

private theorem rim_outer (ha : a ∉ P) (r : G.Regular) (z : G.Point)
    (hz : ¬ G.inside z) (hm : z ∉ G.rimMarks) : ∃ w, z ∈ (G.rimSide r w).pts := by
  obtain ⟨x,d,ho,hx,hseg⟩ := not_not.mp hz
  obtain ⟨w,_,_,he,_⟩ := G.rim_covers ha r x d ho
  refine ⟨w,?_⟩
  rw [he]
  refine ⟨hx,mem_openSegment_of_ne_left_right ?_ ?_ hseg⟩
  · intro hp
    have eq := G.seams.injective x (G.corner_mem x d) hx hp
    exact hm ((G.rim_mem z).mpr ⟨(x,d),ho,eq⟩)
  · intro hp
    have eq := G.seams.injective x (G.corner_mem x (d+1)) hx hp
    exact hm (eq ▸ G.rim_end_mem r ho)

/-- Every exposed arc follows the numbered slots from the original mark
to the next original mark. All intermediate marks are distinct occurrences. -/
def rim (ha : a ∉ P) (r : G.Regular) : G.Rim where
  M := G.rimMarks
  boundary := by
    intro u hu hi
    obtain ⟨⟨x,d⟩,ho,rfl⟩ := (G.rim_mem _).mp hu
    exact hi ⟨x,d,ho,G.corner_mem x d,left_mem_segment ℝ _ _⟩
  terminal := by
    intro u hu
    obtain ⟨⟨x,d⟩,ho,rfl⟩ := (G.rim_mem _).mp hu
    exact (G.outside_terminals ho).1
  original := G.rimOriginal
  sites i hi := by
    let j : Fin (R.n + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact (G.slot_pos (G.rim_orig_slot j)).trans (G.rim_first j)
  start := Equiv.refl _
  stop := G.rimStop ha r
  side := G.rimSide r
  out w z hz := by
    have hu := G.rim_side_mem r w hz
    exact fun hi => hi ⟨_,_,G.rim_out w,hu.1,openSegment_subset_segment ℝ _ _ hu.2⟩
  unmarked w z hz := G.rim_unmarked (G.rim_out w) (G.rim_side_mem r w hz)
  outer := G.rim_outer ha r
  label w := (G.rimGap w).val
  unique w z hz := by
    have hu := G.rim_side_mem r w hz
    exact G.exposed_label (G.rim_out w) hu.1 hu.2
  walk := G.rim_walk ha r
  side_spec w := ⟨_,_,G.rim_out w,G.rim_start w,rfl,G.rim_side r w,rfl⟩
  covers := G.rim_covers ha r
  marked m := ⟨_,_,(G.rim_limits m).1,(G.rim_limits m).2,G.rim_slot m⟩
  original_slot := G.rim_orig_slot

variable {G}

theorem Rim.label_spec (H : G.Rim) {w : ↥H.M} {x : G.Index} {d : Fin 3}
    (ho : G.outside x d) (he : G.corner x d = (H.start w).val) : H.label w = x.1.val := by
  obtain ⟨v,hv,_,_,hl⟩ := H.covers x d ho
  have hw : w = v := H.start.injective (Subtype.ext (he.symm.trans hv))
  rwa [hw]

theorem Rim.classify (H : G.Rim) (r : G.Regular) (m : ↥H.M) :
    (∃ i : Fin (R.n + 1), m = H.original i.val) ∨
    ∃ i k, (G i).C.inner.length < k ∧ k < (G i).last ∧ G.Slot i k m.val := by
  obtain ⟨i,k,hk,hl,hs⟩ := H.marked m
  rcases hk.eq_or_lt with rfl | hk
  · exact .inl ⟨i,Subtype.ext (r.agree hs (H.original_slot i))⟩
  · exact .inr ⟨i,k,hk,hl,hs⟩

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.rim
#print axioms GilbertPollak.Plane.Plans.Rim.label_spec
#print axioms GilbertPollak.Plane.Plans.Rim.classify
