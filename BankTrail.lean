import Obstacle

/-! A bank of an embedded tree, traversed with the gap on the left.
Each turn at a junction is strictly positive. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set
variable {a b c d t : ℂ} {S : Set ℂ} {P : Finset ℂ} {L : List ℂ}

structure Step (S : Set ℂ) (P : Finset ℂ) (a b : ℂ) : Prop where
  ne : a ≠ b
  sub : segment ℝ a b ⊆ S
  clean : Clear S a b
  free : ∀ x ∈ openSegment ℝ a b, x ∉ P

inductive Trail (S : Set ℂ) (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → Prop
  | last {a b : ℂ} (edge : Step S P a b) : Trail S P a b [] b
  | step {a b c t : ℂ} {L : List ℂ} (edge : Step S P a b) (corner : Corner S a b c)
      (rest : Trail S P b c L t) : Trail S P a b (c::L) t

theorem Trail.first (h : Trail S P a b L t) : Step S P a b := by
  cases h with
  | last edge => exact edge
  | step edge => exact edge

/-- An unambiguous record of a gap chain including its two ends. -/
def Chain (S : Set ℂ) (P : Finset ℂ) (a t : ℂ) (path : List ℂ) : Prop :=
  ∃ b L, path = a :: b :: L ∧ Trail S P a b L t

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Trail.first
