import Routes
import ExtendTrail
import FrameEdge
import ForkSector

/-! Contour traversal of an embedded full tree. Each gap is followed
in the direction that keeps its vacant sector on the left. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap Rows
open scoped Classical

namespace Contour

variable {S U : Set ℂ} {P Q : Finset ℂ} {a b t o x y z : ℂ} {L K : List ℂ}

/-- A trail together with the exclusion of marked points at its turns. -/
private structure Bank (S : Set ℂ) (P : Finset ℂ) (a b : ℂ) (L : List ℂ) (t : ℂ) :
    Prop where
  trail : Trail S P a b L t
  avoid : ∀ z ∈ (b::L).dropLast, z ∉ P

private theorem single (e : Step S P a b) : Bank S P a b [] b :=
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
private theorem Bank.join (h : Bank S P a b L x) (g : Bank S P x y K t)
    (hx : x ∉ P) (prev : (a::b::L).dropLast.getLast? = some z)
    (angle : 0 < area z x y ∧ Vacant S z x y) : Bank S P a b (L ++ y::K) t := by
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
  ∀ ⦃a b : ℂ⦄ ⦃L : List ℂ⦄ ⦃t : ℂ⦄, Bank S P a b L t → Bank U Q a b L t

private theorem Enlarges.route (h : Enlarges S U P Q)
    (r : ∃ (x : ℂ) (L : List ℂ), Trail S P a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ P) ∧ L ≠ []) :
    ∃ (x : ℂ) (L : List ℂ), Trail U Q a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ Q) ∧ L ≠ [] := by
  obtain ⟨b, L, tr, avoid, ne⟩ := r
  have f := h (Bank.mk tr avoid)
  exact ⟨b, L, f.trail, f.avoid, ne⟩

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

end Contour

open Contour

variable {u a b : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P : Finset ℂ} {l : ℝ} {S : Set ℂ}

/-- In the two routes incident to the anchor the neighbor of the anchor
is the first junction of the tree. Each internal route includes at
least one junction where two child banks have been joined. -/
theorem Embedded.routes (T : Embedded u p X Y i j E a b P l S) (hu : ‖u‖ = 1) :
    (∃ (x : ℂ) (L : List ℂ), Gap.Trail S (insert a P) (p (i+1)) x L a ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧
      (p (i+1)::x::L).dropLast.getLast? = some b) ∧
    (∃ L, Gap.Trail S (insert a P) a b L (p j) ∧
      ∀ z ∈ (b::L).dropLast, z ∉ insert a P) ∧
    ∀ k, i < k → k < j → ∃ (x : ℂ) (L : List ℂ),
      Gap.Trail S (insert a P) (p (k+1)) x L (p k) ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧ L ≠ [] := by
  induction T with
  | @tip i a b hab leaf base =>
    obtain ⟨_, _, _, ab, ba⟩ :=
      (Embedded.tip (X := X) (Y := Y) (u := u) hab leaf base).frame_edge
    rw [leaf]
    refine ⟨⟨a, [], .last ba, by simp, rfl⟩, ⟨[], .last ab, by simp⟩, ?_⟩
    intro k hk hk'
    omega
  | @fork i k j E F a b c d P Q l r S U hab base tl tr dis bal pos sib stem ih ir =>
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
    obtain ⟨⟨x, L, enterL, freeL, prevL⟩, ⟨K, exitL, avoidL⟩, midL⟩ := ih
    obtain ⟨⟨y, M, enterR, freeR, prevR⟩, ⟨N, exitR, avoidR⟩, midR⟩ := ir
    have left := gl (Bank.mk enterL freeL)
    have inwards := left.join (Contour.single ba) omitB prevL turnL
    have outwards := (Contour.single ab).join (gr (Bank.mk exitR avoidR))
      omitB (z := a) rfl turnR
    refine ⟨⟨x, L ++ [a], inwards.trail, inwards.avoid, previous left.trail a⟩,
      ⟨d::N, outwards.trail, outwards.avoid⟩, ?_⟩
    intro m hm hm'
    rcases lt_trichotomy m k with lt | eq | gt
    · exact gl.route (midL m hm lt)
    · subst m
      have middle := (gr (Bank.mk enterR freeR)).join (gl (Bank.mk exitL avoidL))
        omitB prevR turnM
      exact ⟨y, M ++ c::K, middle.trail, middle.avoid, by simp⟩
    · exact gr.route (midR m gt hm')

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Embedded.routes
