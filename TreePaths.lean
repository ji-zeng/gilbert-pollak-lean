import Construction
import TraceDef

/-! A simultaneous choice of the ordered paths of an embedded tree.
The same paths record the fork splices and the geometric bank conditions. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap Rows
open scoped Classical

variable {u a b : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {f : ℕ → List ℂ}

namespace Traces
variable (T : Traces u p X Y i j E a b P l S f)

include T

/-- The two outer rows traverse the stem in opposite directions. -/
theorem endpoints : ∃ L K, f i = L ++ [b,a] ∧ f j = a::b::K := by
  cases T with
  | tip _ _ _ fi fj => exact ⟨[], [], fi, fj⟩
  | fork _ _ _ _ _ _ _ _ _ gi hj _ _ fi fj =>
    obtain ⟨L, hL⟩ := gi
    obtain ⟨K, hK⟩ := hj
    exact ⟨L, K, by rw [fi, hL, List.append_assoc]; rfl, by rw [fj, hK]⟩

private theorem structure_of_row :
    ∀ m, i ≤ m → m ≤ j → (f m).Nodup ∧ (∀ z ∈ f m, z ∈ S) ∧
      (a ∈ f m ↔ m = i ∨ m = j) := by
  induction T with
  | @tip i a b f hab _ _ fi fj =>
    intro m lo hi
    have ha := left_mem_segment ℝ a b
    have hb := right_mem_segment ℝ a b
    rcases (show m = i ∨ m = i+1 by omega) with rfl | rfl
    · simp [fi, hab.symm, ha, hb]
    · simp [fj, hab, ha, hb]
  | @fork i k j E F a b c d P Q l r S U f g h hab _ tl tr _ _ _ sib stem
      _ _ _ gk fi fj fk fl fr ih ir =>
    have hik := tl.embedded.layout.disk.lt
    have hkj := tr.embedded.layout.disk.lt
    have outside : a ∉ S ∪ U := fun ha => hab (stem a (left_mem_segment ℝ a b) ha)
    have ha : a ∈ segment ℝ a b ∪ (S ∪ U) := Or.inl (left_mem_segment ℝ _ _)
    intro m lo hi
    rcases lo.eq_or_lt with rfl | lo
    · obtain ⟨nd, sub, _⟩ := ih i le_rfl hik.le
      rw [fi]
      refine ⟨List.nodup_append.mpr ⟨nd, by simp, ?_⟩, ?_, by simp⟩
      · intro w hw z hz eq
        have he := eq.trans (List.mem_singleton.mp hz)
        exact outside (Or.inl (he ▸ sub w hw))
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact Or.inr (Or.inl (sub z hz))
        · exact (List.mem_singleton.mp hz).symm ▸ ha
    rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨nd, sub, _⟩ := ir m hkj.le le_rfl
      rw [fj]
      refine ⟨List.nodup_cons.mpr ⟨fun h => outside (Or.inr (sub a h)), nd⟩,
        ?_, by simp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact Or.inr (Or.inr (sub z hz))
    suffices pack : (f m).Nodup ∧ ∀ z ∈ f m, z ∈ S ∪ U by
      refine ⟨pack.1, fun z hz => Or.inr (pack.2 z hz), ?_⟩
      exact iff_of_false (fun h => outside (pack.2 a h)) (by omega)
    rcases lt_trichotomy m k with lt | eq | gt
    · rw [fl m lo lt]
      obtain ⟨nd, sub, _⟩ := ih m lo.le lt.le
      exact ⟨nd, fun z hz => Or.inl (sub z hz)⟩
    · subst m
      obtain ⟨ndL, subL, _⟩ := ih k hik.le le_rfl
      obtain ⟨ndR, subR, _⟩ := ir k le_rfl hkj.le
      obtain ⟨K, he⟩ := gk
      rw [he, List.nodup_cons] at ndL
      rw [he] at subL
      rw [fk, he, List.tail_cons]
      refine ⟨List.nodup_append.mpr ⟨ndR, ndL.2, ?_⟩, ?_⟩
      · intro w hw z hz eq
        subst w
        have hb := sib z (subL z (List.mem_cons_of_mem _ hz)) (subR z hw)
        exact ndL.1 (hb ▸ hz)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact Or.inr (subR z hz)
        · exact Or.inl (subL z (List.mem_cons_of_mem _ hz))
    · rw [fr m gt hi]
      obtain ⟨nd, sub, _⟩ := ir m gt.le hi.le
      exact ⟨nd, fun z hz => Or.inr (sub z hz)⟩

theorem nodup (m : ℕ) (lo : i ≤ m) (hi : m ≤ j) : (f m).Nodup :=
  (T.structure_of_row m lo hi).1

theorem support (m : ℕ) (lo : i ≤ m) (hi : m ≤ j) : ∀ z ∈ f m, z ∈ S :=
  (T.structure_of_row m lo hi).2.1

theorem anchor (m : ℕ) (lo : i ≤ m) (hi : m ≤ j) :
    a ∈ f m ↔ m = i ∨ m = j :=
  (T.structure_of_row m lo hi).2.2

end Traces

/-- The trace recursion leaves values outside the branch interval free. -/
theorem Embedded.traces (T : Embedded u p X Y i j E a b P l S) :
    ∃ f, Traces u p X Y i j E a b P l S f := by
  induction T with
  | @tip i a b hab leaf base =>
    let f (m : ℕ) := if m = i then [b,a] else [a,b]
    exact ⟨f, .tip hab leaf base (by simp [f]) (by simp [f])⟩
  | @fork i k j E F a b c d P Q l r S U hab base tl tr dis bal pos sib stem ih ir =>
    obtain ⟨g, left⟩ := ih
    obtain ⟨h, right⟩ := ir
    obtain ⟨A, B, gi, gk⟩ := left.endpoints
    obtain ⟨C, D, hk, hj⟩ := right.endpoints
    have hik := tl.layout.disk.lt
    have hkj := tr.layout.disk.lt
    let f (m : ℕ) := if m = i then g i ++ [a] else if m = j then a :: h j
      else if m = k then h k ++ (g k).tail else if m < k then g m else h m
    refine ⟨f, .fork hab base left right dis bal pos sib stem
      ⟨A ++ [c], by rw [gi, List.append_assoc]; rfl⟩ ⟨d::D, hj⟩
      ⟨C ++ [d], by rw [hk, List.append_assoc]; rfl⟩ ⟨c::B, gk⟩
      ?_ ?_ ?_ ?_ ?_⟩
    · simp [f]
    · simp [f, (hik.trans hkj).ne']
    · simp [f, hik.ne', hkj.ne]
    · intro m lo hi
      simp [f, lo.ne', (hi.trans hkj).ne, hi.ne, hi]
    · intro m lo hi
      simp [f, (hik.trans lo).ne', hi.ne, lo.ne', lo.not_gt]

namespace PathAssembly

variable {S U : Set ℂ} {P Q : Finset ℂ} {a b t o x y z : ℂ} {L K : List ℂ}

/-- A trail together with the exclusion of marked points at its turns. -/
private structure CheckedTrail (S : Set ℂ) (P : Finset ℂ) (a b : ℂ) (L : List ℂ) (t : ℂ) :
    Prop where
  trail : Trail S P a b L t
  avoid : ∀ z ∈ (b::L).dropLast, z ∉ P

private theorem single (e : Step S P a b) : CheckedTrail S P a b [] b :=
  ⟨.last e, by simp⟩

private theorem vertices (h : Trail S P a b L t) : ∀ z ∈ (b::L).dropLast, z ∈ S := by
  induction h with
  | last => simp
  | @step a b c t L edge _ _ ih =>
    intro z hz
    rw [List.dropLast_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact edge.sub (right_mem_segment ℝ _ _)
    · exact ih z hz

private theorem ends (h : Trail S P a b L t) :
    (b::L).dropLast ++ [t] = b::L := by
  induction h with
  | last => rfl
  | step _ _ _ ih => rw [List.dropLast_cons_cons, List.cons_append, ih]

private theorem previous (h : Trail S P a b L t) (y : ℂ) :
    (a::b::(L ++ [y])).dropLast.getLast? = some t := by
  change ((a::b::L) ++ [y]).dropLast.getLast? = some t
  rw [List.dropLast_append_cons]
  simp only [List.dropLast_singleton, List.append_nil, List.getLast?_cons_cons]
  exact List.getLast?_eq_some_iff.mpr ⟨_, (ends h).symm⟩

private theorem last_step (h : Trail S P a b L t)
    (prev : (a::b::L).dropLast.getLast? = some z) : Step S P z t := by
  induction h with
  | @last a b edge =>
    have hz : a = z := Option.some.inj prev
    exact hz ▸ edge
  | step _ _ _ ih =>
    apply ih
    simpa only [List.dropLast_cons_cons, List.getLast?_cons_cons] using prev

/-- Only the common endpoint becomes a new internal vertex. -/
private theorem CheckedTrail.join (h : CheckedTrail S P a b L x) (g : CheckedTrail S P x y K t)
    (hx : x ∉ P) (prev : (a::b::L).dropLast.getLast? = some z)
    (angle : 0 < area z x y ∧ Vacant S z x y) : CheckedTrail S P a b (L ++ y::K) t := by
  refine ⟨h.trail.concat g.trail ?_, ?_⟩
  · intro w hw
    have eq := Option.some.inj (hw.symm.trans prev)
    subst w
    exact ⟨angle.1, (last_step h.trail prev).clean, g.trail.first.clean, angle.2⟩
  · intro w hw
    change w ∈ ((b::L) ++ y::K).dropLast at hw
    rw [List.dropLast_append_cons, List.mem_append] at hw
    rcases hw with hw | hw
    · rw [← ends h.trail, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact h.avoid w hw
      · exact hx
    · exact g.avoid w hw

private def Enlarges (S U : Set ℂ) (P Q : Finset ℂ) : Prop :=
  ∀ ⦃a b : ℂ⦄ ⦃L : List ℂ⦄ ⦃t : ℂ⦄, CheckedTrail S P a b L t → CheckedTrail U Q a b L t

private theorem Enlarges.route {M : List ℂ} (h : Enlarges S U P Q)
    (r : ∃ (x : ℂ) (L : List ℂ), M = a::x::L ∧ Trail S P a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ P) ∧ L ≠ []) :
    ∃ (x : ℂ) (L : List ℂ), M = a::x::L ∧ Trail U Q a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ Q) ∧ L ≠ [] := by
  obtain ⟨b, L, he, tr, avoid, ne⟩ := r
  have f := h (CheckedTrail.mk tr avoid)
  exact ⟨b, L, he, f.trail, f.avoid, ne⟩

private theorem enlarge (hu : IsClosed U) (meet : ∀ x ∈ S, x ∈ U → x = o)
    (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U) (endpt : o ∈ P) :
    Enlarges S (S ∪ U) P Q := by
  intro a b L t h
  have ne (w : ℂ) (hw : w ∈ (b::L).dropLast) : w ≠ o :=
    fun eq => h.avoid w hw (eq.symm ▸ endpt)
  refine ⟨h.trail.extend hu meet term endpt ?_ ?_, ?_⟩
  · intro w hw
    apply ne w
    cases L with
    | nil => simp at hw
    | cons c K => exact List.mem_cons_of_mem _ hw
  · intro hb
    cases L with
    | nil => rfl
    | cons c K => exact (ne b (by simp) hb).elim
  · intro w hw hq
    rcases term w hq with hp | hu'
    · exact h.avoid w hw hp
    · exact ne w hw (meet w (vertices h.trail w hw) hu')

/-- Add the stem and the other child at once. This preserves even the
two banks incident to the root of the child. -/
private theorem grow_fork (P : Finset ℂ) (hu : IsClosed U)
    (leaves : ∀ x ∈ insert b Q, x ∈ U)
    (siblings : ∀ x ∈ S, x ∈ U → x = b)
    (stem : ∀ x ∈ segment ℝ a b, x ∈ S ∪ U → x = b) :
    Enlarges S (segment ℝ a b ∪ (S ∪ U)) (insert b P) (insert a (P ∪ Q)) := by
  have hseg : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (continuous_const.add
      (continuous_id.smul continuous_const))).isClosed
  rw [Set.union_left_comm]
  refine enlarge (hseg.union hu) ?_ ?_ (mem_insert_self _ _)
  · intro x hx hh
    rcases hh with hh | hh
    · exact stem x hh (Or.inl hx)
    · exact siblings x hx hh
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inr (Or.inl (left_mem_segment ℝ _ _))
    rcases mem_union.mp hx with hx | hx
    · exact Or.inl (mem_insert_of_mem hx)
    · exact Or.inr (Or.inr (leaves x (mem_insert_of_mem hx)))

end PathAssembly

open PathAssembly

/-- Every row from the trace recursion is a geometric trail. For the two
outer rows the point next to the anchor is the other end of the stem. -/
theorem Traces.routes (T : Traces u p X Y i j E a b P l S f) (hu : ‖u‖ = 1) :
    (∃ (x : ℂ) (L : List ℂ), f i = p (i+1)::x::L ∧
      Trail S (insert a P) (p (i+1)) x L a ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧
      (p (i+1)::x::L).dropLast.getLast? = some b) ∧
    (∃ L, f j = a::b::L ∧ Trail S (insert a P) a b L (p j) ∧
      ∀ z ∈ (b::L).dropLast, z ∉ insert a P) ∧
    ∀ k, i < k → k < j → ∃ (x : ℂ) (L : List ℂ), f k = p (k+1)::x::L ∧
      Trail S (insert a P) (p (k+1)) x L (p k) ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧ L ≠ [] := by
  induction T with
  | @tip i a b f hab leaf base fi fj =>
    obtain ⟨_, _, _, ab, ba⟩ :=
      (Embedded.tip (X := X) (Y := Y) (u := u) hab leaf base).frame_edge
    rw [leaf]
    refine ⟨⟨a, [], fi, .last ba, by simp, rfl⟩, ⟨[], fj, .last ab, by simp⟩, ?_⟩
    intro k hk hk'
    omega
  | @fork i k j E F a b c d P Q l r S U f g h hab base leftTrace rightTrace
      dis bal pos sib stem _ _ _ _ fi fj fk fl fr ih ir =>
    have tl := leftTrace.embedded
    have tr := rightTrace.embedded
    obtain ⟨_, _, _, ab, ba⟩ :=
      (Embedded.fork hab base tl tr dis bal pos sib stem).frame_edge
    obtain ⟨sc, ps, bp, _, _⟩ := tl.frame_edge
    obtain ⟨uc, qu, bq, _, _⟩ := tr.frame_edge
    have omitB : b ∉ insert a (P ∪ Q) := by simp [hab.symm, bp, bq]
    have gl := grow_fork P uc.isClosed qu sib stem
    have gr : Enlarges U (segment ℝ a b ∪ (S ∪ U)) (insert b Q) (insert a (P ∪ Q)) := by
      rw [Set.union_comm S U, Finset.union_comm P Q]
      exact grow_fork Q sc.isClosed ps (fun x hx hy => sib x hy hx)
        (fun x hx hy => stem x hx (Or.symm hy))
    obtain ⟨turnL, turnM, turnR⟩ := Embedded.fork_angles hu hab tl tr bal pos
    obtain ⟨⟨x, L, gi, enterL, freeL, prevL⟩, ⟨K, gk, exitL, avoidL⟩, midL⟩ := ih
    obtain ⟨⟨y, M, hk, enterR, freeR, prevR⟩, ⟨N, hj, exitR, avoidR⟩, midR⟩ := ir
    have left := gl (CheckedTrail.mk enterL freeL)
    have inwards := left.join (PathAssembly.single ba) omitB prevL turnL
    have outwards := (PathAssembly.single ab).join (gr (CheckedTrail.mk exitR avoidR))
      omitB (z := a) rfl turnR
    refine ⟨⟨x, L ++ [a], by rw [fi, gi]; rfl, inwards.trail, inwards.avoid,
      previous left.trail a⟩, ⟨d::N, by rw [fj, hj], outwards.trail, outwards.avoid⟩, ?_⟩
    intro m hm hm'
    rcases lt_trichotomy m k with lt | eq | gt
    · rw [fl m hm lt]
      exact gl.route (midL m hm lt)
    · subst m
      have middle := (gr (CheckedTrail.mk enterR freeR)).join (gl (CheckedTrail.mk exitL avoidL))
        omitB prevR turnM
      exact ⟨y, M ++ c::K, by rw [fk, hk, gk]; rfl, middle.trail, middle.avoid, by simp⟩
    · rw [fr m gt hm']
      exact gr.route (midR m gt hm')

/-- At the root all contour rows run between genuine consecutive marks,
and each passes through at least one junction. -/
theorem Reciprocal.tree_paths (R : Reciprocal a b P l)
    (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) :
    ∃ f, Traces R.u R.p R.X R.Y 0 R.n R.E a b P l S f ∧
      ∀ i ≤ R.n, (f i).Nodup ∧ ∃ (x : ℂ) (L : List ℂ),
        f i = R.p (Network.nextMark R.n i)::x::L ∧
        Trail S (insert a P) (R.p (Network.nextMark R.n i)) x L (R.p i) ∧
        (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧ L ≠ [] := by
  obtain ⟨f, traces⟩ := T.traces
  obtain ⟨⟨x, L, fi, left, free, prev⟩, ⟨K, fj, right, avoid⟩, middle⟩ := traces.routes R.hu
  have nb : b ∉ insert a P := T.no_fork (by
    rw [card_insert_of_notMem T.frame_edge.2.2.1] at many
    omega)
  refine ⟨f, traces, ?_⟩
  intro i hi
  refine ⟨traces.nodup i (Nat.zero_le i) hi, ?_⟩
  rcases hi.eq_or_lt with rfl | lt
  · rw [show Network.nextMark R.n R.n = 0 by simp [Network.nextMark], R.root]
    refine ⟨b, K, fj, right, avoid, ?_⟩
    rintro rfl
    have eq : b = R.p R.n := by simpa using (PathAssembly.ends right).symm
    exact nb (eq.symm ▸ R.site_mem le_rfl)
  rw [show Network.nextMark R.n i = i+1 by simp [Network.nextMark, lt]]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [R.root]
    refine ⟨x, L, fi, left, free, ?_⟩
    rintro rfl
    have eq : R.p 1 = b := by simpa using prev
    exact nb (eq ▸ R.site_mem lt)
  exact middle i pos lt

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Traces.endpoints
#print axioms GilbertPollak.Plane.Traces.nodup
#print axioms GilbertPollak.Plane.Traces.support
#print axioms GilbertPollak.Plane.Traces.anchor
#print axioms GilbertPollak.Plane.Embedded.traces
#print axioms GilbertPollak.Plane.Traces.routes
#print axioms GilbertPollak.Plane.Reciprocal.tree_paths
