module

public import GPProof.Comparison

/-!
# The tree trace, face orders and contact
-/

@[expose] public section

/-! ## MeshBase -/
section
/-! The canonical vertices, sides and interior of the pasted triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem site_tile (x : G.Index) (d : Fin 3) : G.site x d ∈ G.seams.seam x x := by
  rw [show G.seams.seam x x = G.triangle x from G.pasting.glued_tile x]
  exact subset_convexHull ℝ _ (mem_range_self d)

def corner (x : G.Index) (d : Fin 3) := G.seams.lift x (G.site x d) (G.site_tile x d)

theorem corner_mem (x : G.Index) (d : Fin 3) : G.corner x d ∈ G.seams.part x :=
  G.seams.mem _ _ _

@[simp] theorem corner_pos (x : G.Index) (d : Fin 3) :
    G.seams.pos (G.corner x d) = G.site x d := rfl

def Slot (i : Fin (R.n + 1)) (k : ℕ) (u : G.Point) : Prop :=
  ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.slot x d = k ∧ G.corner x d = u

def OpenSide (x : G.Index) (d : Fin 3) (u : G.Point) : Prop :=
  u ∈ G.seams.part x ∧ G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))

def ClosedSide (x : G.Index) (d : Fin 3) (u : G.Point) : Prop :=
  u ∈ G.seams.part x ∧ G.seams.pos u ∈ segment ℝ (G.site x d) (G.site x (d+1))

def inside (u : G.Point) : Prop := ¬ ∃ x d, G.outside x d ∧ G.ClosedSide x d u

def bankSlot (i : Fin (R.n+1)) (k : ℕ) := k = (G i).last ∨ k ≤ (G i).C.inner.length

/-- Order and distinctness of the tree vertices within any individual bank. -/
def Simple : Prop := ∀ i k m, G.bankSlot i k → G.bankSlot i m →
    (G i).pos k = (G i).pos m → k = m

/-- Equality of vertices sharing a slot and no unintended identifications
of slots. Different gaps can only share bank vertices. -/
structure Regular : Prop where
  exists_slot : ∀ i k, k ≤ (G i).last → ∃ u, G.Slot i k u
  agree : ∀ {i k u v}, G.Slot i k u → G.Slot i k v → u = v
  unique : ∀ {i k m u}, G.Slot i k u → G.Slot i m u → k = m
  separate : ∀ {i j k m u}, i ≠ j → G.Slot i k u → G.Slot j m u → G.bankSlot i k
  across : ∀ {i j k m u v}, G.Slot i k u → G.Slot j m v →
    G.bankSlot i k → G.bankSlot j m → (G i).pos k = (G j).pos m → u = v

theorem slot_pos {i k u} (h : G.Slot i k u) : G.seams.pos u = (G i).pos k := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := h
  rfl

theorem slot_gap {i k u} (h : G.Slot i k u) : G.gap i.val u := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := h
  exact ⟨x,rfl,G.corner_mem x d⟩

theorem at_slot (x : G.Index) (d : Fin 3) : G.Slot x.1 (G.slot x d) (G.corner x d) :=
  ⟨x,d,rfl,rfl,rfl⟩

theorem slot_le (x : G.Index) (d : Fin 3) : G.slot x d ≤ (G x.1).last := by
  exact ((G x.1).ears.limits _ _ (G.dart x d)).2.1

theorem matched_mem {x y : G.Index} {d e : Fin 3} {u : G.Point} (m : G.Match x y d e)
    (hu : G.ClosedSide x d u) : u ∈ G.seams.part y := by
  change y ∈ u.val.2
  rw [G.seams.incident hu.1]
  exact G.pasting.glued_pair (G.mem_common.mpr ⟨d,e,m,hu.2⟩)

theorem matched_corner {x y : G.Index} {d e : Fin 3} (m : G.Match x y d e) :
    G.corner x d = G.corner y (e+1) :=
  G.seams.injective y (G.matched_mem m ⟨G.corner_mem _ _,left_mem_segment ℝ _ _⟩)
    (G.corner_mem _ _) m.1

end GilbertPollak.Plane.Plans
end
end

/-! ## TraceDef -/
section
/-! The ordered walks of an embedded branch, including their precise
splice at a fork. The row at the split visits the common vertex once. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows
open scoped Classical

inductive Traces (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) :
    ℕ → ℕ → Edges → ℂ → ℂ → Finset ℂ → ℝ → Set ℂ → (ℕ → List ℂ) → Prop
  | tip {i : ℕ} {a b : ℂ} {f : ℕ → List ℂ} (hab : a ≠ b) (leaf : p (i+1) = b)
      (base : vec u (X i) (Y i) - vec u (X (i+1)) (Y (i+1)) = ray a b)
      (fi : f i = [b,a]) (fj : f (i+1) = [a,b]) :
      Traces u p X Y i (i+1) (fun s t => s = i ∧ t = i+1) a b {b}
        (dist a b) (segment ℝ a b) f
  | fork {i k j : ℕ} {E F : Edges} {a b c d : ℂ} {P Q : Finset ℂ} {l r : ℝ}
      {S U : Set ℂ} {f g h : ℕ → List ℂ}
      (hab : a ≠ b) (base : vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b)
      (left : Traces u p X Y i k E b c P l S g)
      (right : Traces u p X Y k j F b d Q r U h)
      (apart : Disjoint P Q) (balance : ray b a + ray b c + ray b d = 0)
      (positive : det X Y i j < det X Y i k + det X Y k j)
      (siblings : ∀ x ∈ S, x ∈ U → x = b)
      (stem : ∀ x ∈ segment ℝ a b, x ∈ S ∪ U → x = b)
      (gi : ∃ li, g i = li ++ [b]) (hj : ∃ rj, h j = b :: rj)
      (hk : ∃ lk, h k = lk ++ [b]) (gk : ∃ rk, g k = b :: rk)
      (fi : f i = g i ++ [a]) (fj : f j = a :: h j) (fk : f k = h k ++ (g k).tail)
      (fl : ∀ m, i < m → m < k → f m = g m)
      (fr : ∀ m, k < m → m < j → f m = h m) :
      Traces u p X Y i j (fun s t => E s t ∨ F s t ∨ (s = i ∧ t = j))
        a b (P ∪ Q) (dist a b + l + r) (segment ℝ a b ∪ (S ∪ U)) f

theorem Traces.embedded {u a b : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    {i j : ℕ} {E : Edges} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {f : ℕ → List ℂ}
    (T : Traces u p X Y i j E a b P l S f) : Embedded u p X Y i j E a b P l S := by
  induction T with
  | tip hab leaf base => exact .tip hab leaf base
  | fork hab base _ _ dis bal pos sib stem _ _ _ _ _ _ _ _ _ ih ir =>
    exact .fork hab base ih ir dis bal pos sib stem

end GilbertPollak.Plane
end
end

/-! ## Follows -/
section
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

abbrev RootTrace (R : Reciprocal a b P l) (S : Set ℂ) (f : ℕ → List ℂ) :=
  Traces R.u R.p R.X R.Y 0 R.n R.E a b P l S f

def Plans.Follows (G : Plans R S) (f : ℕ → List ℂ) : Prop :=
  ∀ i : Fin (R.n + 1), f i.val = R.p (Network.nextMark R.n i.val)::(G i).C.first::(G i).C.inner

end GilbertPollak.Plane
end
end

/-! ## TreePaths -/
section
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
end
end

/-! ## TraceEdges -/
section
/-!
Directed edge occurrences in the contour walks.

A fork contributes opposite traversals of the stem. At the middle row
the two child walks share their joining vertex. A pair of consecutive
vertices in the resulting row belongs to one of the original walks.
Disjointness of the embedded subtrees prevents any nondegenerate edge
from belonging to both.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows
open scoped Classical

variable {u a b x y : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    {i k j m n r s : ℕ} {E F : Edges} {P : Finset ℂ} {l : ℝ} {S U : Set ℂ}
    {f g h : ℕ → List ℂ}

/-- The row m lies in the subtree interval and traverses x followed by y. -/
def BankStep (f : ℕ → List ℂ) (i j m : ℕ) (x y : ℂ) : Prop :=
  i ≤ m ∧ m ≤ j ∧ [x,y] <:+: f m

/-- The oriented reciprocal edge r → s labels a physical edge x → y.
Its right bank r traverses y → x. Its left bank s traverses x → y. -/
def BankBase (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) (i j : ℕ) (E : Edges)
    (f : ℕ → List ℂ) (r s : ℕ) (x y : ℂ) : Prop :=
  E r s ∧ BankStep f i j r y x ∧ BankStep f i j s x y ∧
    ∃ (F : Edges) (Q : Finset ℂ) (l : ℝ), Layout u p X Y r s F x y Q l

namespace Traces

private theorem pair_cons (x y a b : ℂ) (K : List ℂ) :
    [x,y] <:+: a :: b :: K ↔ (x = a ∧ y = b) ∨ [x,y] <:+: b :: K := by
  rw [List.infix_cons_iff]
  simp

private theorem pair_single (x y b : ℂ) : ¬ [x,y] <:+: [b] := by
  simp [List.infix_cons_iff]

private theorem pair_two (x y a b : ℂ) :
    [x,y] <:+: [a,b] ↔ x = a ∧ y = b := by
  rw [pair_cons, or_iff_left (pair_single _ _ _)]

/-- Concatenation at a shared vertex b contributes no extra edge. -/
theorem pair_splice (x y b : ℂ) (L K : List ℂ) :
    [x,y] <:+: (L ++ b :: K) ↔ [x,y] <:+: (L ++ [b]) ∨ [x,y] <:+: b :: K := by
  induction L with
  | nil => simp only [List.nil_append, pair_single, false_or]
  | cons a L ih =>
    have hp : [x,y] <+: a :: (L ++ b :: K) ↔ [x,y] <+: a :: (L ++ [b]) := by
      cases L <;> simp
    rw [List.cons_append, List.cons_append, List.infix_cons_iff, hp, ih, ← or_assoc,
      ← List.infix_cons_iff]

private def stem (i j : ℕ) (a b : ℂ) (m : ℕ) (x y : ℂ) : Prop :=
  (m = i ∧ x = b ∧ y = a) ∨ (m = j ∧ x = a ∧ y = b)

private theorem tip_steps (fi : f i = [b,a]) (fj : f (i+1) = [a,b]) :
    BankStep f i (i+1) = stem i (i+1) a b := by
  funext m x y
  apply propext
  unfold BankStep stem
  by_cases hl : m = i
  · subst m
    rw [fi, pair_two]
    grind
  by_cases hr : m = i+1
  · subst m
    rw [fj, pair_two]
    grind
  grind

private theorem fork_steps (hik : i < k) (hkj : k < j)
    (gi : ∃ li, g i = li ++ [b]) (hj : ∃ rj, h j = b :: rj)
    (hk : ∃ lk, h k = lk ++ [b]) (gk : ∃ rk, g k = b :: rk)
    (fi : f i = g i ++ [a]) (fj : f j = a :: h j) (fk : f k = h k ++ (g k).tail)
    (fl : ∀ m, i < m → m < k → f m = g m)
    (fr : ∀ m, k < m → m < j → f m = h m) :
    BankStep f i j = fun m x y =>
      BankStep g i k m x y ∨ BankStep h k j m x y ∨ stem i j a b m x y := by
  funext m x y
  apply propext
  unfold BankStep stem
  by_cases hl : m = i
  · subst m
    obtain ⟨L, hL⟩ := gi
    rw [fi, hL, List.append_assoc, List.singleton_append, pair_splice, pair_two]
    grind
  by_cases hr : m = j
  · subst m
    obtain ⟨K, hK⟩ := hj
    rw [fj, hK, pair_cons]
    grind
  by_cases hm : m = k
  · subst m
    obtain ⟨L, hL⟩ := hk
    obtain ⟨K, hK⟩ := gk
    rw [fk, hL, hK, List.tail_cons, List.append_assoc, List.singleton_append, pair_splice]
    grind
  by_cases h₁ : i < m ∧ m < k
  · rw [fl m h₁.1 h₁.2]
    grind
  by_cases h₂ : k < m ∧ m < j
  · rw [fr m h₂.1 h₂.2]
    grind
  grind

private abbrev Walks := ℕ → ℂ → ℂ → Prop

/-- Simultaneous induction invariant. The row relation may temporarily
describe just the stem, or the union of any two of the three pieces. -/
private structure Incidence (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ)
    (A : Walks) (E : Edges) (S : Set ℂ) : Prop where
  inside : ∀ {m x y}, A m x y → x ≠ y ∧ segment ℝ x y ⊆ S
  unique : ∀ {m n x y}, A m x y → A n x y → m = n
  mate : ∀ {m x y}, A m x y → ∃ n, A n y x ∧ (E m n ∨ E n m)
  dual : ∀ {r s}, E r s →
    ∃ x y, A r y x ∧ A s x y ∧
      (∃ (F : Edges) (Q : Finset ℂ) (l : ℝ), Layout u p X Y r s F x y Q l) ∧
      ∀ {x' y'}, A r y' x' → A s x' y' → x' = x ∧ y' = y

private theorem stem_incidence (T : Layout u p X Y i j E a b P l) :
    Incidence u p X Y (stem i j a b) (fun r s => r = i ∧ s = j) (segment ℝ a b) := by
  have hab := T.full.ne
  have hij := T.disk.lt
  constructor
  · intro m x y he
    rcases he with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨hab.symm, (segment_symm ℝ _ _).subset⟩
    · exact ⟨hab, Set.Subset.rfl⟩
  · intro m n x y h₁ h₂
    unfold stem at h₁ h₂
    grind
  · intro m x y he
    rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨j, .inr ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  · rintro r s ⟨rfl, rfl⟩
    refine ⟨a, b, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩, ⟨E, P, l, T⟩, ?_⟩
    intro x y he _
    unfold stem at he
    grind

variable {A B : Walks}

private theorem Incidence.increasing (H : Incidence u p X Y A E S)
    (he : E r s) : r < s := by
  obtain ⟨_, _, _, _, ⟨_, _, _, T⟩, _⟩ := H.dual he
  exact T.disk.lt

/-- Two pieces meeting only at a vertex cannot share a directed edge. -/
private theorem Incidence.separate (H : Incidence u p X Y A E S)
    (K : Incidence u p X Y B F U) (meet : ∀ z ∈ S, z ∈ U → z = b)
    (h₁ : A m x y) (h₂ : B n x y) : False := by
  obtain ⟨hne, hs⟩ := H.inside h₁
  have hu := (K.inside h₂).2
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  exact hne ((meet _ (hs hx) (hu hx)).trans (meet _ (hs hy) (hu hy)).symm)

/-- If r → s belongs to the first piece, opposite walks at r and s
cannot use the second piece. This uses the order r < s. -/
private theorem Incidence.restrict (H : Incidence u p X Y A E S)
    (K : Incidence u p X Y B F U) (meet : ∀ z ∈ S, z ∈ U → z = b)
    (apart : ∀ r s, E r s → F r s → False)
    (he : E r s) (h₁ : A r y x ∨ B r y x) (h₂ : A s x y ∨ B s x y) :
    A r y x ∧ A s x y := by
  rcases h₁ with ha | hb
  · obtain ⟨_, hh, _⟩ := H.mate ha
    exact ⟨ha, h₂.resolve_right (H.separate K meet hh)⟩
  · obtain ⟨n, hh, hn⟩ := K.mate hb
    have hs := h₂.resolve_left (fun hs => H.separate K meet hs hh)
    have hns := K.unique hh hs
    subst n
    exfalso
    rcases hn with h | h
    · exact apart r s he h
    · exact (H.increasing he).asymm (K.increasing h)

private theorem Incidence.merge (H : Incidence u p X Y A E S)
    (K : Incidence u p X Y B F U) (meet : ∀ z ∈ S, z ∈ U → z = b)
    (apart : ∀ r s, E r s → F r s → False) :
    Incidence u p X Y (fun m x y => A m x y ∨ B m x y) (fun r s => E r s ∨ F r s)
      (S ∪ U) := by
  constructor
  · intro m x y h
    rcases h with ha | hb
    · obtain ⟨hne, hsub⟩ := H.inside ha
      exact ⟨hne, hsub.trans Set.subset_union_left⟩
    · obtain ⟨hne, hsub⟩ := K.inside hb
      exact ⟨hne, hsub.trans Set.subset_union_right⟩
  · intro m n x y h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact H.unique h h'
    · exact (H.separate K meet h h').elim
    · exact (H.separate K meet h' h).elim
    · exact K.unique h h'
  · intro m x y h
    rcases h with h | h
    · obtain ⟨n, hn, he⟩ := H.mate h
      exact ⟨n, .inl hn, he.imp Or.inl Or.inl⟩
    · obtain ⟨n, hn, he⟩ := K.mate h
      exact ⟨n, .inr hn, he.imp Or.inr Or.inr⟩
  · intro r s he
    rcases he with he | he
    · obtain ⟨x, y, hr, hs, hL, huniq⟩ := H.dual he
      refine ⟨x, y, .inl hr, .inl hs, hL, ?_⟩
      intro c d h₁ h₂
      obtain ⟨ha, hb⟩ := H.restrict K meet apart he h₁ h₂
      exact huniq ha hb
    · obtain ⟨x, y, hr, hs, hL, huniq⟩ := K.dual he
      refine ⟨x, y, .inr hr, .inr hs, hL, ?_⟩
      intro c d h₁ h₂
      obtain ⟨ha, hb⟩ := K.restrict H (fun z hz h => meet z h hz)
        (fun r s hf he => apart r s he hf) he h₁.symm h₂.symm
      exact huniq ha hb

private theorem incidence (T : Traces u p X Y i j E a b P l S f) :
    Incidence u p X Y (BankStep f i j) E S := by
  induction T with
  | @tip i a b f hab leaf base fi fj =>
    rw [tip_steps fi fj]
    exact stem_incidence (.tip hab leaf base)
  | @fork i k j E F a b c d P Q l r S U f g h hab base left right dis bal pos sib join
      gi hj hk gk fi fj fk fl fr ih ir =>
    have tl := left.embedded.layout
    have tr := right.embedded.layout
    have hik := tl.disk.lt
    have hkj := tr.disk.lt
    have hs := stem_incidence (Layout.fork hab base tl tr dis bal pos)
    have hR := ir.merge hs (fun z hz he => join z he (Or.inr hz)) (by
      rintro s t hF ⟨rfl, rfl⟩
      have := tr.disk.bounds hF
      omega)
    rw [fork_steps hik hkj gi hj hk gk fi fj fk fl fr,
      Set.union_comm (segment ℝ a b), Set.union_assoc]
    refine ih.merge hR (b := b) ?_ ?_
    · intro z hz h
      rcases h with hu | hs
      · exact sib z hz hu
      · exact join z hs (Or.inl hz)
    · intro s t hE h
      have h₁ := tl.disk.bounds hE
      rcases h with hF | he
      · have h₂ := tr.disk.bounds hF
        omega
      · omega

variable (T : Traces u p X Y i j E a b P l S f)
include T

/-- Every bank step is a nondegenerate straight segment in the embedded tree. -/
theorem edge_in_tree (e : BankStep f i j m x y) : x ≠ y ∧ segment ℝ x y ⊆ S :=
  T.incidence.inside e

theorem edge_endpoints (e : BankStep f i j m x y) : x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨hne, hs⟩ := T.edge_in_tree e
  exact ⟨hne, hs (left_mem_segment ℝ x y), hs (right_mem_segment ℝ x y)⟩

/-- A fixed ordered pair determines its row. -/
theorem unique_row (e : BankStep f i j m x y) (e' : BankStep f i j n x y) : m = n :=
  T.incidence.unique e e'

theorem row_of_pair (e : BankStep f i j m x y) : ∃! n, BankStep f i j n x y :=
  ⟨m, e, fun _ e' => T.unique_row e' e⟩

/-- The opposite traversal also occurs in exactly one row. -/
theorem reverse_row (e : BankStep f i j m x y) : ∃! n, BankStep f i j n y x := by
  obtain ⟨_, e', _⟩ := T.incidence.mate e
  exact T.row_of_pair e'

theorem opposite_rows (e : BankStep f i j m x y) (e' : BankStep f i j n y x) :
    E m n ∨ E n m := by
  obtain ⟨k, hk, h⟩ := T.incidence.mate e
  rwa [T.unique_row hk e'] at h

theorem reverse_distinct (e : BankStep f i j m x y) (e' : BankStep f i j n y x) :
    m ≠ n := by
  rcases T.opposite_rows e e' with h | h
  · exact (T.incidence.increasing h).ne
  · exact (T.incidence.increasing h).ne'

/-- The physical coordinates of the shared edge determine the base
of a genuine subtree layout with the specified ordered indices. -/
theorem layout_of_steps (he : E r s)
    (er : BankStep f i j r y x) (es : BankStep f i j s x y) :
    ∃ (F : Edges) (Q : Finset ℂ) (l : ℝ), Layout u p X Y r s F x y Q l := by
  obtain ⟨_, _, _, _, hL, huniq⟩ := T.incidence.dual he
  obtain ⟨rfl, rfl⟩ := huniq er es
  exact hL

/-- Assign the two bank rows and the subtree orientation to an arbitrary
directed occurrence. The second case reverses the given physical edge. -/
theorem edge_labels (e : BankStep f i j m x y) :
    ∃ n, BankBase u p X Y i j E f n m x y ∨ BankBase u p X Y i j E f m n y x := by
  obtain ⟨n, e', h⟩ := T.incidence.mate e
  refine ⟨n, ?_⟩
  rcases h with he | he
  · exact .inr ⟨he, e, e', T.layout_of_steps he e e'⟩
  · exact .inl ⟨he, e', e, T.layout_of_steps he e' e⟩

/-- Every reciprocal edge is realized by a pair of opposed bank steps. -/
theorem edge_of_E (he : E r s) : ∃ x y, BankBase u p X Y i j E f r s x y := by
  obtain ⟨x, y, hr, hs, hL, _⟩ := T.incidence.dual he
  exact ⟨x, y, he, hr, hs, hL⟩

/-- Conversely the row pair determines both ordered physical endpoints. -/
theorem unique_edge {x' y' : ℂ} (he : E r s)
    (hr : BankStep f i j r y x) (hs : BankStep f i j s x y)
    (hr' : BankStep f i j r y' x') (hs' : BankStep f i j s x' y') : x = x' ∧ y = y' := by
  obtain ⟨_, _, _, _, _, huniq⟩ := T.incidence.dual he
  obtain ⟨hx, hy⟩ := huniq hr hs
  obtain ⟨hx', hy'⟩ := huniq hr' hs'
  exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩

end Traces
end GilbertPollak.Plane
end
end

/-! ## TraceJunction -/
section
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
end

/-! ## TraceMeet -/
section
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
end

/-! ## MeshDarts -/
section
/-!
Find the actual indexed triangles on the two sides of each interior
dart. For diagonals the numbering of one ear decomposition suffices.
Across a bank we use the gap label of the reversed bank and the
simplicity of the bank within that gap.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

private theorem face_of_dart {k m : ℕ} {L : List Gap.Face}
    (h : (k,m) ∈ Gap.darts L) :
    ∃ f ∈ L, (k,m) = (f.1,f.2.1) ∨ (k,m) = (f.2.1,f.2.2) ∨ (k,m) = (f.2.2,f.1) := by
  induction L with
  | nil => simp [Gap.darts] at h
  | cons f L ih =>
    have he : Gap.darts (f :: L) =
        (f.1,f.2.1) :: (f.2.1,f.2.2) :: (f.2.2,f.1) :: Gap.darts L := rfl
    rw [he, List.mem_cons, List.mem_cons, List.mem_cons] at h
    rcases h with h | h | h | h
    · exact ⟨f, by simp, .inl h⟩
    · exact ⟨f, by simp, .inr (.inl h)⟩
    · exact ⟨f, by simp, .inr (.inr h)⟩
    · obtain ⟨g, hg, hg'⟩ := ih h
      exact ⟨g, List.mem_cons.mpr (.inr hg), hg'⟩

/-- A dart in the list belongs to an actual numbered triangle. -/
theorem dart_exists (i : Fin (R.n+1)) (k m : ℕ) (h : (k,m) ∈ Gap.darts (G i).faces) :
    ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.slot x d = k ∧ G.slot x (d+1) = m := by
  obtain ⟨f, hf, he⟩ := face_of_dart h
  obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hf
  rcases he with he | he | he
  · exact ⟨⟨i,n⟩, 0, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · exact ⟨⟨i,n⟩, 1, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · exact ⟨⟨i,n⟩, 2, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- Each bank has a reversed partner in exactly one other gap. The
condition specifies a gap label, not a triangle occurrence. -/
def bankPairs : Prop :=
  ∀ x d, G.bank x d → ∃ j : Fin (R.n+1), j ≠ x.1 ∧
    (∃ (y : G.Index) (e : Fin 3), y.1 = j ∧ G.Match x y d e) ∧
    (∀ y e, G.Match x y d e → y.1 = j)

variable {x y : G.Index} {d e : Fin 3} {u : G.Point}

/-- A nonperimeter dart has a reversed dart in the very same gap. -/
theorem diagonal_mate (hb : ¬ G.bank x d) (ho : ¬ G.outside x d) :
    ∃ (y : G.Index) (e : Fin 3), x.1 = y.1 ∧ G.Match x y d e := by
  have hr : (G.slot x (d+1), G.slot x d) ∈ Gap.darts (G x.1).faces := by
    by_contra hn
    have hh := ((G x.1).incidence.2 _ _).mp ⟨G.dart x d, hn⟩
    rcases hh with ⟨_, he, hl⟩ | he
    · rcases lt_or_ge (G.slot x d) (G x.1).C.inner.length with hi | hi
      · exact hb (.inr ⟨hi, he⟩)
      · exact ho ⟨hi, he, hl⟩
    · exact hb (.inl he)
  obtain ⟨y, e, hy, h₁, h₂⟩ := G.dart_exists _ _ _ hr
  refine ⟨y, e, hy.symm, ?_, ?_, .inl ⟨hy.symm, h₂.symm, h₁.symm⟩⟩
  · unfold site; rw [hy, h₂]
  · unfold site; rw [hy, h₁]

theorem bank_slots (hb : G.bank x d) :
    G.bankSlot x.1 (G.slot x d) ∧ G.bankSlot x.1 (G.slot x (d+1)) := by
  unfold bankSlot
  rcases hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨.inl h₁, .inr (by omega)⟩
  · exact ⟨.inr h₁.le, .inr (by omega)⟩

private theorem slot_of_site (hs : G.Simple) (hi : x.1 = y.1)
    (hx : G.bankSlot x.1 (G.slot x d)) (hy : G.bankSlot y.1 (G.slot y e))
    (he : G.site x d = G.site y e) : G.slot x d = G.slot y e := by
  unfold site at he
  rw [hi] at he hx
  exact hs _ _ _ hx hy he

/-- Within the selected opposite gap, simplicity recovers the slot
numbers, and uniqueness of the ordered dart recovers the triangle. -/
theorem bank_only (hs : G.Simple) (hp : G.bankPairs) (hb : G.bank x d)
    (m : G.Match x y d e) : G.Only x d y := by
  obtain ⟨j, hj, _, hl⟩ := hp x d hb
  have other (v : G.Index) (f : Fin 3) (h : G.Match x v d f) : G.bank v f := by
    have hn : x.1 ≠ v.1 := by rw [hl v f h]; exact hj.symm
    exact (h.2.2.resolve_left (fun h' => hn h'.1)).2.2
  intro v f h
  have hi := (hl v f h).trans (hl y e m).symm
  obtain ⟨hv, hv'⟩ := G.bank_slots (other v f h)
  obtain ⟨hy, hy'⟩ := G.bank_slots (other y e m)
  exact G.same_index (d := f) (e := e) hi
    (G.slot_of_site hs hi hv hy (h.2.1.symm.trans m.2.1))
    (G.slot_of_site hs hi hv' hy' (h.1.symm.trans m.1))

/-- The nonexposed darts have a unique mate on both sides. -/
theorem mate (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3}
    (ho : ¬ G.outside x d) :
    ∃ y e, G.Match x y d e ∧ G.Only x d y ∧ G.Only y e x := by
  by_cases hb : G.bank x d
  · obtain ⟨j, hj, ⟨y, e, hy, m⟩, _⟩ := hp x d hb
    have hn : x.1 ≠ y.1 := by rw [hy]; exact hj.symm
    have hb' := (m.2.2.resolve_left (fun h => hn h.1)).2.2
    exact ⟨y, e, m, G.bank_only hs hp hb m, G.bank_only hs hp hb' (G.reverse m)⟩
  · obtain ⟨y, e, hi, m⟩ := G.diagonal_mate hb ho
    exact ⟨y, e, m, G.diagonal_only m hi, G.diagonal_only (G.reverse m) hi.symm⟩

theorem open_full (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3} {u : G.Point}
    (ho : ¬ G.outside x d)
    (hu : G.OpenSide x d u) : Nonempty (G.sheets.Tiling u Set.univ) := by
  obtain ⟨_, _, m, h, g⟩ := G.mate hs hp ho
  exact G.paired_full m h g hu.1 hu.2

private theorem opposite_next {w : G.Index} (h : G.Only x d y)
    (hu : G.OpenSide x d u) (hw : G.seams.pos u ∈ G.common x w) : w = y := by
  obtain ⟨f, g, m, hz⟩ := G.mem_common.mp hw
  have he := G.side_index hu.2 hz
  subst f
  exact h w g m

theorem opposite_side (m : G.Match x y d e) (hu : G.OpenSide x d u) : G.OpenSide y e u := by
  refine ⟨G.matched_mem m ⟨hu.1, openSegment_subset_segment ℝ _ _ hu.2⟩, ?_⟩
  rw [← m.1, ← m.2.1, openSegment_symm]
  exact hu.2

private theorem connection (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    G.pasting.Linked (G.seams.pos u) x y := by
  have h : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u, ⟨hx,hy⟩, rfl⟩
  exact h.2

/-- At an open paired side the two indices exhaust all the incident
triangles, even if some projected tiles coincide. -/
theorem paired_indices (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : G.OpenSide x d u) (w : G.Index) (hw : u ∈ G.seams.part w) :
    w = x ∨ w = y := by
  by_contra hn
  have hout : w ∉ ({x,y} : Set G.Index) := by simpa using hn
  obtain ⟨v,hv,k,hk,hp⟩ := G.connection hx.1 hw {x,y} (mem_insert _ _) hout
  apply hk
  rcases mem_insert_iff.mp hv with he | he
  · subst v
    rw [G.opposite_next h hx hp]
    simp
  · have eq : v = y := he
    subst v
    rw [G.opposite_next g (G.opposite_side m hx) hp]
    simp

theorem open_inside (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3} {u : G.Point}
    (ho : ¬ G.outside x d)
    (hu : G.OpenSide x d u) : G.inside u := by
  obtain ⟨y, e, m, h, g⟩ := G.mate hs hp ho
  rintro ⟨w, f, hout, hw⟩
  rcases G.paired_indices m h g hu w hw.1 with h' | h'
  · subst w
    have eq := G.side_index hu.2 hw.2
    subst f
    exact ho hout
  · subst w
    have eq := G.side_index (G.opposite_side m hu).2 hw.2
    subst f
    exact G.outside_free hout x d (G.reverse m)

theorem open_match (hs : G.Simple) (hp : G.bankPairs) (ne : x ≠ y)
    (hx : G.OpenSide x d u) (hy : u ∈ G.seams.part y) :
    ∃ e, G.Match x y d e := by
  have ho : ¬ G.outside x d := fun h => ne (G.exposed_single h hx.1 hx.2 hy).symm
  obtain ⟨z, e, m, h, g⟩ := G.mate hs hp ho
  have he := (G.paired_indices m h g hx y hy).resolve_left ne.symm
  subst z
  exact ⟨e, m⟩

private theorem contact_side (ne : x ≠ y) (hx : u ∈ G.seams.part x)
    (hy : u ∈ G.seams.part y) : (∃ d, G.corner x d = u) ∨ ∃ d, G.OpenSide x d u := by
  obtain ⟨v,hv,w,_,hw⟩ := G.connection hx hy {x} rfl ne.symm
  have hv' : v = x := hv
  subst v
  obtain ⟨d, _, _, he⟩ := G.mem_common.mp hw
  rw [← insert_endpoints_openSegment] at he
  rcases he with he | he | he
  · left
    exact ⟨d, G.seams.injective x (G.corner_mem _ _) hx (Eq.symm he)⟩
  · left
    exact ⟨d+1, G.seams.injective x (G.corner_mem _ _) hx (Eq.symm he)⟩
  · exact .inr ⟨d, hx, he⟩

/-- A common intrinsic point of two distinct triangles is a corner
of both or lies on an open side matched directly between them. -/
theorem contact_cases (hs : G.Simple) (hp : G.bankPairs) {x y : G.Index} {u : G.Point}
    (ne : x ≠ y)
    (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    (∃ d e, G.corner x d = u ∧ G.corner y e = u) ∨
      ∃ d e, G.OpenSide x d u ∧ G.Match x y d e := by
  rcases G.contact_side ne hx hy with ⟨d, hd⟩ | ⟨d, hd⟩
  · rcases G.contact_side ne.symm hy hx with ⟨e, he⟩ | ⟨e, he⟩
    · exact .inl ⟨d, e, hd, he⟩
    · obtain ⟨f, m⟩ := G.open_match hs hp ne.symm he hx
      exact .inr ⟨f, e, G.opposite_side m he, G.reverse m⟩
  · obtain ⟨e, m⟩ := G.open_match hs hp ne hd hy
    exact .inr ⟨d, e, hd, m⟩

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshOrder -/
section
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
end
end

/-! ## MeshFaces -/
section
/-! Face incidence at a vertex and convexity after deleting the boundary. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem side_zero {a b z : ℂ} (h : z ∈ segment ℝ a b) : area a b z = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [area,add_sub_cancel_left]
  simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem tri_mem {x : G.Index} {u : G.Point} (h : u ∈ G.seams.part x) :
    G.seams.pos u ∈ G.triangle x := by
  rw [← G.tile_image]
  exact ⟨u,h,rfl⟩

theorem third (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  revert i j
  decide

theorem corner_end {x : G.Index} {d e : Fin 3}
    (h : G.site x e ∈ segment ℝ (G.site x d) (G.site x (d+1))) :
    e = d ∨ e = d+1 := by
  rcases third d e with h|h|he
  · exact .inl h
  · exact .inr h
  · rw [he] at h
    exact ((G.cyclic x d).ne' (side_zero h)).elim

theorem unique_site (x : G.Index) : Function.Injective (G.site x) := by
  intro d e h
  rcases third d e with he|he|he
  · exact he.symm
  · rw [he] at h
    have hp := G.cyclic x d
    rw [← h] at hp
    simp [area,wedge] at hp
  · rw [he] at h
    have hp := G.cyclic x d
    rw [← h] at hp
    simp [area,wedge] at hp

theorem unique_corner (x : G.Index) : Function.Injective (G.corner x) :=
  fun _ _ h => G.unique_site x (congrArg G.seams.pos h)

/-- A tag for any non-bank vertex. The tag is retained on every
elementary identification, independently of the developed position. -/
def tag (i : Fin (R.n + 1)) (k : ℕ) : Option (Fin (R.n + 1) × ℕ) :=
  if G.bankSlot i k then none else some (i,k)

theorem bankSlot_pair {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    G.bankSlot x.1 (G.slot x d) ∧ G.bankSlot x.1 (G.slot x (d+1)) := by
  unfold bankSlot
  rcases h with ⟨he,hz⟩|⟨hl,he⟩
  · exact ⟨.inl he,.inr (by omega)⟩
  · exact ⟨.inr hl.le,.inr (by omega)⟩

theorem tag_match {x y : G.Index} {d e : Fin 3} (m : G.Match x y d e) :
    G.tag x.1 (G.slot x d) = G.tag y.1 (G.slot y (e+1)) := by
  rcases m.2.2 with ⟨he,h,_⟩|⟨_,hx,hy⟩
  · rw [he,h]
  · simp [tag,(G.bankSlot_pair hx).1,(G.bankSlot_pair hy).2]


theorem corner_class {x y : G.Index} {d : Fin 3} (h : G.corner x d ∈ G.seams.part y) :
    ∃ e, G.corner y e = G.corner x d ∧ G.tag y.1 (G.slot y e) = G.tag x.1 (G.slot x d) := by
  let U := {z : G.Index | ∃ e, G.corner z e = G.corner x d ∧
    G.tag z.1 (G.slot z e) = G.tag x.1 (G.slot x d)}
  have hh : G.site x d ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨_,⟨G.corner_mem x d,h⟩,rfl⟩
  have linked : G.pasting.Linked (G.site x d) x y := hh.2
  by_contra hn
  obtain ⟨v,⟨i,hi,ht⟩,w,hw,hvw⟩ := linked U ⟨d,rfl,rfl⟩ hn
  obtain ⟨k,j,m,hz⟩ := G.mem_common.mp hvw
  have he : G.site v i = G.site x d := congrArg G.seams.pos hi
  rw [← he] at hz
  apply hw
  rcases G.corner_end hz with rfl|eq
  · exact ⟨j+1,(G.matched_corner m).symm.trans hi,(G.tag_match m).symm.trans ht⟩
  · rw [eq] at hi ht
    exact ⟨j,(G.matched_corner (G.reverse m)).trans hi,(G.tag_match (G.reverse m)).trans ht⟩

theorem corner_transport {x y : G.Index} {d : Fin 3} (h : G.corner x d ∈ G.seams.part y) :
    ∃ e, G.corner y e = G.corner x d := by
  obtain ⟨e,he,_⟩ := G.corner_class h
  exact ⟨e,he⟩

theorem tag_eq {i j k m u} (hx : G.Slot i k u) (hy : G.Slot j m u) :
    G.tag i k = G.tag j m := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := hx
  obtain ⟨y,e,rfl,rfl,he⟩ := hy
  obtain ⟨f,hf,ht⟩ := G.corner_class (show G.corner x d ∈ G.seams.part y by
    rw [← he]; exact G.corner_mem _ _)
  rw [G.unique_corner y (hf.trans he.symm)] at ht
  exact ht.symm

theorem slot_unique (hs : G.Simple) {i k m u} (hx : G.Slot i k u) (hy : G.Slot i m u) : k = m := by
  have h := G.tag_eq hx hy
  by_cases hb : G.bankSlot i k <;> by_cases hc : G.bankSlot i m
  · exact hs i k m hb hc ((G.slot_pos hx).symm.trans (G.slot_pos hy))
  · simp [tag,hb,hc] at h
  · simp [tag,hb,hc] at h
  · simpa [tag,hb,hc] using h

theorem slot_separate {i j k m u} (h : i ≠ j) (hx : G.Slot i k u) (hy : G.Slot j m u) :
    G.bankSlot i k := by
  by_contra hn
  have he := G.tag_eq hx hy
  by_cases hj : G.bankSlot j m <;> simp [tag,hn,hj,h] at he

theorem strict_inside {x : G.Index} {u : G.Point} (hx : u ∈ G.seams.part x)
    (h : ∀ d, 0 < area (G.site x d) (G.site x (d+1)) (G.seams.pos u)) :
    G.inside u ∧ ∀ y, u ∈ G.seams.part y → y=x := by
  have one (y) (hy : u ∈ G.seams.part y) : y = x := by
    by_contra hn
    have hh : G.seams.pos u ∈ G.seams.seam x y := by
      rw [← G.seams.intersection]
      exact ⟨u,⟨hx,hy⟩,rfl⟩
    have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
    obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl hn
    have hv' : v = x := hv
    subst v
    obtain ⟨d,_,_,he⟩ := G.mem_common.mp hw
    exact (h d).ne' (side_zero he)
  refine ⟨?_,one⟩
  rintro ⟨y,d,_,hy,he⟩
  rw [one y hy] at he
  exact (h d).ne' (side_zero he)

end GilbertPollak.Plane.Plans

namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem coords (a b c z : ℂ) :
    area b c z • a + area c a z • b + area a b z • c =
      (area b c z + area c a z + area a b z) • z := by
  apply Complex.ext <;>
    simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

theorem side_of_zero {x : G.Index} {d : Fin 3} {z : ℂ} (h : z ∈ G.triangle x)
    (he : area (G.site x d) (G.site x (d+1)) z = 0) :
    z ∈ segment ℝ (G.site x d) (G.site x (d+1)) := by
  have hl := G.side_support x (d+1) h
  have hr := G.side_support x (d+2) h
  rw [show d+1+1 = d+2 by fin_cases d <;> rfl] at hl
  rw [show d+2+1 = d by fin_cases d <;> rfl] at hr
  have hc := coords (G.site x d) (G.site x (d+1)) (G.site x (d+2)) z
  have hp := G.cyclic x d
  rw [← Gap.split _ _ _ z, he,zero_add] at hp
  rw [he,zero_smul,add_zero,add_zero] at hc
  apply mem_segment_iff_div.mpr
  refine ⟨_,_,hl,hr,hp,?_⟩
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,hc,inv_smul_smul₀ hp.ne']

end GilbertPollak.Plane.Plans
end
end

/-! ## TracePlan -/
section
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
end
end

/-! ## MeshPairs -/
section
/-!
The walk along the tree in a gap starts in the last slot of the gap
and continues through slots 0 to the length of its inner list.
The trace gives both the simplicity of this walk and the unique gap
containing the reverse of each directed step.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

private theorem inner_get (i : Fin (R.n+1)) (k : ℕ) (hk : k ≤ (G i).C.inner.length) :
    ((G i).C.first :: (G i).C.inner)[k]? = some ((G i).pos k) := by
  have hlt : k < ((G i).C.first :: (G i).C.inner).length := by
    simpa only [List.length_cons] using Nat.lt_succ_iff.mpr hk
  have he := (G i).slots.2.1 k _ (List.getElem?_eq_getElem hlt)
  rw [zero_add] at he
  exact (List.getElem?_eq_getElem hlt).trans (congrArg some he.symm)

private theorem bank_position (hf : G.Follows f) (i : Fin (R.n+1)) (k : ℕ) (hk : G.bankSlot i k) :
    ∃ n, (f i.val)[n]? = some ((G i).pos k) ∧ k = if n = 0 then (G i).last else n-1 := by
  rcases hk with rfl | hle
  · refine ⟨0, ?_, by simp⟩
    rw [hf i]
    exact congrArg some (G i).slots.first.1.symm
  · refine ⟨k+1, ?_, by simp⟩
    rw [hf i]
    exact G.inner_get i k hle

theorem simple_of_trace (T : RootTrace R S f) (hf : G.Follows f) : G.Simple := by
  intro i k m hk hm he
  obtain ⟨u, hu, hu'⟩ := G.bank_position hf i k hk
  obtain ⟨v, hv, hv'⟩ := G.bank_position hf i m hm
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp hv
  have hd := T.nodup i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
  have huv : u = v := hd.getElem_inj_iff.mp (e₁.trans (he.trans e₂.symm))
  rw [huv] at hu'
  exact hu'.trans hv'.symm

private theorem pair_at {L : List ℂ} {c d : ℂ} :
    [c,d] <:+: L ↔ ∃ k, L[k]? = some c ∧ L[k+1]? = some d := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, by simpa using h 0 (by simp), by simpa [Nat.add_comm] using h 1 (by simp)⟩
  · rintro ⟨k, h₁, h₂⟩
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp h₂
    refine ⟨k, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    intro i hi
    have tmp : i = 0 ∨ i = 1 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases tmp with rfl | rfl
    · simpa using h₁
    · simpa [Nat.add_comm] using h₂

theorem step_of_bank (hf : G.Follows f) {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    BankStep f 0 R.n x.1.val (G.site x d) (G.site x (d+1)) := by
  refine ⟨Nat.zero_le _, Nat.le_of_lt_succ x.1.isLt, ?_⟩
  rw [hf x.1, pair_at]
  unfold site
  rcases h with ⟨h₁, h₂⟩ | ⟨hlt, h₂⟩
  · rw [h₁, h₂]
    exact ⟨0, congrArg some (G x.1).slots.first.1.symm,
      congrArg some (G x.1).slots.first.2.symm⟩
  · rw [h₂]
    exact ⟨G.slot x d + 1, G.inner_get _ _ hlt.le, G.inner_get _ _ hlt⟩

private theorem bank_border (i : Fin (R.n+1)) (k m : ℕ)
    (hb : (k = (G i).last ∧ m = 0) ∨ (k < (G i).C.inner.length ∧ m = k+1)) :
    Gap.Border 0 (G i).last k m := by
  rcases hb with h | ⟨h, e⟩
  · exact .inr h
  · exact .inl ⟨Nat.zero_le _, e, by unfold Gap.Plan.last; omega⟩

private theorem realize {i : Fin (R.n+1)} {k m : ℕ} {c d : ℂ}
    (hb : (k = (G i).last ∧ m = 0) ∨ (k < (G i).C.inner.length ∧ m = k+1))
    (hc : (G i).pos k = c) (hd : (G i).pos m = d) :
    ∃ (x : G.Index) (e : Fin 3), x.1.val = i.val ∧ G.bank x e ∧
      G.site x e = c ∧ G.site x (e+1) = d := by
  have hp := G.bank_border i k m hb
  obtain ⟨x, e, hx, h₁, h₂⟩ := G.dart_exists i k m (((G i).incidence.2 _ _).mpr hp).1
  refine ⟨x, e, congrArg Fin.val hx, ?_, ?_, ?_⟩
  · unfold bank
    rw [hx, h₁, h₂]
    exact hb
  · unfold site
    rw [hx, h₁, hc]
  · unfold site
    rw [hx, h₂, hd]

theorem bank_of_step (hf : G.Follows f) {i : ℕ} {c d : ℂ} (h : BankStep f 0 R.n i c d) :
    ∃ (x : G.Index) (e : Fin 3), x.1.val = i ∧ G.bank x e ∧
      G.site x e = c ∧ G.site x (e+1) = d := by
  let j : Fin (R.n+1) := ⟨i, Nat.lt_succ_iff.mpr h.2.1⟩
  have he : [c,d] <:+: f j.val := h.2.2
  rw [hf j, pair_at] at he
  obtain ⟨n, h₁, h₂⟩ := he
  cases n with
  | zero =>
    exact G.realize (i := j) (k := (G j).last) (m := 0) (.inl ⟨rfl, rfl⟩)
       ((G j).slots.first.1.trans (Option.some.inj h₁))
       ((G j).slots.first.2.trans (Option.some.inj h₂))
  | succ n =>
    change ((G j).C.first :: (G j).C.inner)[n]? = some c at h₁
    change ((G j).C.first :: (G j).C.inner)[n+1]? = some d at h₂
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp h₂
    simp only [List.length_cons] at hlen
    refine G.realize (i := j) (k := n) (m := n+1) (.inr ⟨by omega, rfl⟩) ?_ ?_
    · simpa only [zero_add] using (G j).slots.2.1 n c h₁
    · simpa only [zero_add] using (G j).slots.2.1 (n+1) d h₂

theorem pairs_of_trace (T : RootTrace R S f) (hf : G.Follows f) : G.bankPairs := by
  intro x d hb
  have h := G.step_of_bank hf hb
  obtain ⟨j, hj, _⟩ := T.reverse_row h
  obtain ⟨y, e, hy, hb', hy₁, hy₂⟩ := G.bank_of_step hf hj
  have hne : x.1 ≠ y.1 := fun eq => T.reverse_distinct h hj ((congrArg Fin.val eq).trans hy)
  have m : G.Match x y d e := ⟨hy₂.symm, hy₁.symm, .inr ⟨hne, hb, hb'⟩⟩
  refine ⟨y.1, hne.symm, ⟨y, e, rfl, m⟩, ?_⟩
  intro v g hv
  have hb'' : G.bank v g := by
    rcases hv.2.2 with ⟨hi, h₁, h₂⟩ | h'
    · have hh := G.bank_border x.1 (G.slot x d) (G.slot x (d+1)) hb
      have hrev := G.dart v g
      rw [← hi, ← h₂, ← h₁] at hrev
      exact False.elim ((((G x.1).incidence.2 _ _).mpr hh).2 hrev)
    · exact h'.2.2
  have hv' := G.step_of_bank hf hb''
  rw [← hv.1, ← hv.2.1] at hv'
  exact Fin.ext ((T.unique_row hv' hj).trans hy.symm)

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshRegular -/
section
/-! The quotient identifies exactly the bank occurrences of each
tree vertex. No additional copy on an exposed arc is identified. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

theorem visit_equal (hs : G.Simple) {i : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit i v) (he : G.seams.pos u = G.seams.pos v) : u = v := by
  obtain ⟨j,k,rfl,hk,h₁⟩ := hu
  obtain ⟨m,n,hm,hn,h₂⟩ := hv
  have em : m = j := Fin.ext hm
  subst m
  rw [G.slot_pos h₁,G.slot_pos h₂] at he
  have eq := hs j k n hk hn he
  subst n
  exact G.slot_agree h₁ h₂

private theorem eq_of_step (hf : G.Follows f) (hs : G.Simple) {i j : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit j v) (he : G.seams.pos u = G.seams.pos v)
    (hne : i ≠ j) {z : ℂ} (e : BankStep f 0 R.n i (G.seams.pos u) z)
    (g : BankStep f 0 R.n j z (G.seams.pos u)) : u = v := by
  obtain ⟨x,d,hx,hb,hs₁,hs₂⟩ := G.bank_of_step hf e
  obtain ⟨y,k,hy,hc,ht₁,ht₂⟩ := G.bank_of_step hf g
  have ne : x.1 ≠ y.1 := fun h => hne (hx.symm.trans ((congrArg Fin.val h).trans hy))
  have m : G.Match x y d k := ⟨hs₁.trans ht₂.symm,hs₂.trans ht₁.symm,.inr ⟨ne,hb,hc⟩⟩
  have hx' : G.Visit i (G.corner x d) := ⟨_,_,hx,(G.bank_slots hb).1,G.at_slot _ _⟩
  have hy' : G.Visit j (G.corner y (k+1)) := ⟨_,_,hy,(G.bank_slots hc).2,G.at_slot _ _⟩
  exact (G.visit_equal hs hu hx' hs₁.symm).trans
    ((G.matched_corner m).trans (G.visit_equal hs hy' hv (ht₂.trans he)))

theorem same_vertex (T : RootTrace R S f) (hf : G.Follows f)
    {i j : ℕ} {u v : G.Point} (hu : G.Visit i u) (hv : G.Visit j v)
    (he : G.seams.pos u = G.seams.pos v) : u = v := by
  have hs := G.simple_of_trace T hf
  by_cases hn : i = j
  · subst j
    exact G.visit_equal hs hu hv he
  have hi := G.gap_finite i u (G.visit_gap hu)
  have hj := G.gap_finite j v (G.visit_gap hv)
  have hv' := G.visit_member hf hv
  rw [← he] at hv'
  obtain ⟨z,h⟩ := T.common_vertex R.hu (Nat.zero_le i) hi (Nat.zero_le j) hj hn
    (G.visit_member hf hu) hv'
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact G.eq_of_step hf hs hu hv he hn h₁ h₂
  · rw [he] at h₁ h₂
    exact (G.eq_of_step hf hs hv hu he.symm (Ne.symm hn) h₂ h₁).symm

theorem regular (T : RootTrace R S f) (hf : G.Follows f) : G.Regular where
  exists_slot := G.exists_slot
  agree := G.slot_agree
  unique := G.slot_unique (G.simple_of_trace T hf)
  separate := G.slot_separate
  across := by
    intro i j k m u v hu hv hk hm he
    exact G.same_vertex T hf (i := i.val) (j := j.val) ⟨i,k,rfl,hk,hu⟩ ⟨j,m,rfl,hm,hv⟩
      ((G.slot_pos hu).trans (he.trans (G.slot_pos hv).symm))

end GilbertPollak.Plane.Plans
end
end

/-! ## TraceTurns -/
section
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
end
end

/-! ## TraceContact -/
section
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
end
end
