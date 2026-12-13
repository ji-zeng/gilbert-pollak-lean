import TraceDef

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
#print axioms GilbertPollak.Plane.Traces.pair_splice
#print axioms GilbertPollak.Plane.Traces.edge_in_tree
#print axioms GilbertPollak.Plane.Traces.edge_endpoints
#print axioms GilbertPollak.Plane.Traces.unique_row
#print axioms GilbertPollak.Plane.Traces.row_of_pair
#print axioms GilbertPollak.Plane.Traces.reverse_row
#print axioms GilbertPollak.Plane.Traces.opposite_rows
#print axioms GilbertPollak.Plane.Traces.reverse_distinct
#print axioms GilbertPollak.Plane.Traces.layout_of_steps
#print axioms GilbertPollak.Plane.Traces.edge_labels
#print axioms GilbertPollak.Plane.Traces.edge_of_E
#print axioms GilbertPollak.Plane.Traces.unique_edge
