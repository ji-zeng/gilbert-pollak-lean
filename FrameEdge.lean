import BankTrail

/-!
The initial edge of an embedded branch, in either traversal direction.
The remaining subtrees are compact and touch the initial segment only
at its far endpoint. Hence every point of the open edge has a
neighborhood in which the obstacle stays on the developed edge line.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Set
open scoped Classical Topology

variable {a b u : ℂ} {P : Finset ℂ} {S : Set ℂ}

private theorem reverse_frame_step (h : Gap.Step S P a b) : Gap.Step S P b a := by
  refine ⟨h.ne.symm, ?_, ?_, ?_⟩
  · rw [segment_symm]
    exact h.sub
  · intro x hx
    rw [openSegment_symm] at hx
    refine (h.clean x hx).mono ?_
    intro y hy hS
    rw [Gap.reverse, hy hS, neg_zero]
  · intro x hx
    rw [openSegment_symm] at hx
    exact h.free _ hx

private theorem area_zero_of_segment {y : ℂ} (hy : y ∈ segment ℝ a b) :
    Gap.area a b y = 0 := by
  rw [segment_eq_image'] at hy
  obtain ⟨t, _, rfl⟩ := hy
  rw [Gap.area, add_sub_cancel_left]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- R is the remainder of the branch. For a single edge it is empty.
At a fork it is the union of the two child obstacles. -/
private theorem frame_with_remainder {R : Set ℂ}
    (hne : a ≠ b) (hc : IsCompact R)
    (apart : ∀ x ∈ segment ℝ a b, x ∈ R → x = b)
    (ends : ∀ x ∈ P, x = b ∨ x ∈ R) :
    IsCompact (segment ℝ a b ∪ R) ∧
    (∀ x ∈ insert a P, x ∈ segment ℝ a b ∪ R) ∧ a ∉ P ∧
    Gap.Step (segment ℝ a b ∪ R) (insert a P) a b ∧
    Gap.Step (segment ℝ a b ∪ R) (insert a P) b a := by
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have avoid {x : ℂ} (hx : x ∈ openSegment ℝ a b) : x ≠ a ∧ x ≠ b ∧ x ∉ R := by
    have ha : x ≠ a := fun e => hne (left_mem_openSegment_iff.mp (e ▸ hx))
    have hb : x ≠ b := fun e => hne (right_mem_openSegment_iff.mp (e ▸ hx))
    exact ⟨ha, hb, fun hR => hb (apart x (openSegment_subset_segment ℝ _ _ hx) hR)⟩
  have edge : Gap.Step (segment ℝ a b ∪ R) (insert a P) a b := by
    refine ⟨hne, subset_union_left, ?_, ?_⟩
    · intro x hx
      have hn : ∀ᶠ y in 𝓝 x, y ∉ R :=
        hc.isClosed.isOpen_compl.mem_nhds (avoid hx).2.2
      refine hn.mono ?_
      intro y hy h
      exact area_zero_of_segment (Or.resolve_right h hy)
    · intro x hx hxP
      obtain ⟨ha, hb, hR⟩ := avoid hx
      rcases Finset.mem_insert.mp hxP with he | h
      · exact ha he
      · exact (ends x h).elim hb hR
  refine ⟨hs.union hc, ?_, ?_, edge, reverse_frame_step edge⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Or.inl (left_mem_segment ℝ _ _)
    rcases ends x h with rfl | hR
    · exact Or.inl (right_mem_segment ℝ _ _)
    · exact Or.inr hR
  · intro ha
    exact (ends a ha).elim hne (fun h => hne (apart _ (left_mem_segment ℝ _ _) h))

variable {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges} {l : ℝ}

/-- The whole branch is compact and contains the anchor and all leaves.
Its initial edge is an unobstructed step in both directions. -/
theorem Embedded.frame_edge (T : Embedded u p X Y i j E a b P l S) :
    IsCompact S ∧ (∀ x ∈ insert a P, x ∈ S) ∧ a ∉ P ∧
      Gap.Step S (insert a P) a b ∧ Gap.Step S (insert a P) b a := by
  induction T with
  | @tip i a b h _ _ =>
    simpa only [union_empty] using
      frame_with_remainder (P := {b}) h isCompact_empty
        (fun _ _ hR => hR.elim) (fun _ hx => Or.inl (Finset.mem_singleton.mp hx))
  | @fork i k j E F a b c d P Q l r S U h _ _ _ _ _ _ _ stem ih ir =>
    apply frame_with_remainder h (ih.1.union ir.1) stem
    intro x hx
    right
    rcases Finset.mem_union.mp hx with hP | hQ
    · exact Or.inl (ih.2.1 _ (Finset.mem_insert_of_mem hP))
    · exact Or.inr (ir.2.1 _ (Finset.mem_insert_of_mem hQ))

/-- A branch with more than one leaf starts with a fork at b. Neither
child can contain its own anchor among its leaves. -/
theorem Embedded.no_fork (T : Embedded u p X Y i j E a b P l S) (hs : 1 < P.card) :
    b ∉ insert a P := by
  cases T with
  | tip => simp at hs
  | fork h _ left right _ _ _ _ _ =>
    intro hb
    rcases Finset.mem_insert.mp hb with he | hp
    · exact h he.symm
    · exact (Finset.mem_union.mp hp).elim left.frame_edge.2.2.1 right.frame_edge.2.2.1

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Embedded.frame_edge
#print axioms GilbertPollak.Plane.Embedded.no_fork
