import Plane

/-!
Intrinsic hypotheses on a physical disk. The development is allowed
to overlap itself. In the interior it maps small metric balls isometrically
onto genuine open Euclidean balls. We separately formulate the boundary
sector condition used to control continuity of the envelope.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Metric Set
variable {D : Type*} [MetricSpace D]

structure Atlas (D : Type*) [MetricSpace D] where
  inside : D → Prop
  dev : D → ℂ
  continuous : Continuous dev
  chart : ∀ o, inside o → ∃ r > 0,
    (∀ y ∈ ball o r, inside y) ∧
    (∀ y ∈ ball o r, ∀ z ∈ ball o r, dist (dev y) (dev z) = dist y z) ∧
    ∀ w ∈ ball (dev o) r, ∃ y ∈ ball o r, dev y = w

namespace Atlas
variable (A : Atlas D)

structure Line (x : D) (v : ℂ) where
  lo : ℝ
  hi : ℝ
  move : ℝ → D
  origin : move 0 = x
  bounds : lo < 0 ∧ 0 < hi
  interior : ∀ t, lo < t → t < hi → A.inside (move t)
  ends : ¬ A.inside (move lo) ∧ ¬ A.inside (move hi)
  straight : ∀ t ∈ Icc lo hi, A.dev (move t) = A.dev x + t • v
  length : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, dist (move s) (move t) ≤ |s-t|

def ConvexHeight (u : D → ℝ) : Prop :=
  Continuous u ∧ ∀ x, A.inside x → ∃ d > 0, ∀ y z,
    dist y x < d → dist z x < d →
    A.dev y + A.dev z = 2 * A.dev x → 2 * u x ≤ u y + u z

def Radial : Prop :=
  ∀ x, ¬ A.inside x → ∃ r > 0, ∀ y, A.inside y → dist y x < r →
    ∃ (f : ℝ → D) (v : ℂ), f 0 = x ∧ f (dist y x) = y ∧
      ContinuousOn f (Icc 0 r) ∧ (∀ t ∈ Ioo 0 r, A.inside (f t)) ∧
      (∀ t ∈ Icc 0 r, A.dev (f t) = A.dev x + t • v)

def Greatest (g u : D → ℝ) : Prop :=
  A.ConvexHeight u ∧ (∀ x, ¬ A.inside x → u x = g x) ∧
  ∀ f, A.ConvexHeight f → (∀ x, ¬ A.inside x → f x = g x) → ∀ x, f x ≤ u x

theorem interior_open : IsOpen {x | A.inside x} := by
  refine Metric.isOpen_iff.mpr ?_
  intro x hx
  obtain ⟨r, hr, h, _⟩ := A.chart x hx
  exact ⟨r,hr,fun y hy => h y hy⟩

end Atlas
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Atlas.interior_open
