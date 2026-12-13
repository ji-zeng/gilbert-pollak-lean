import Branches

/-!
A full tree with a chosen root leaf in the complex Euclidean plane.
The first segment goes from the anchor a to b. In a fork, b has exactly
three incident rays. All segments have positive length, and the sum of
the outgoing unit vectors at each junction is zero.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

inductive Full : ℂ → ℂ → Finset ℂ → ℝ → Prop
  | tip {a b : ℂ} (h : a ≠ b) : Full a b {b} (dist a b)
  | fork {P Q : Finset ℂ} {l r : ℝ} {a b c d : ℂ}
      (h : a ≠ b) (left : Full b c P l) (right : Full b d Q r)
      (apart : Disjoint P Q)
      (balance : (a-b) / (↑(dist b a) : ℂ) + (c-b) / (↑(dist b c) : ℂ) +
          (d-b) / (↑(dist b d) : ℂ) = 0) : Full a b (P ∪ Q) (dist a b + l + r)

theorem Full.ne {a b : ℂ} {P : Finset ℂ} {l : ℝ} (t : Full a b P l) : a ≠ b := by
  cases t with
  | tip h => exact h
  | fork h => exact h

theorem Full.branch {a b : ℂ} {P : Finset ℂ} {l : ℝ} (t : Full a b P l) :
    Branch a P l := by
  induction t with
  | tip => exact .tip _ _
  | fork _ _ _ apart _ ih ir => exact .fork _ _ ih ir apart
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Full.branch
