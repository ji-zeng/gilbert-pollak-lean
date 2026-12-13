import BoundaryArc
import Pieces

/-!
Geometric input at the boundary, one chord at a time.
An oriented open chord from p to q has a left side and a right side.
On a disk, the left side meets the boundary on the walk from q to p.
The predicate below uses this individual separation property, without a
simultaneous subdivision or a choice of faces.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

inductive Walk {W M : Type*} (start stop : W → M) [DecidableEq W] :
    M → M → Finset W → Prop
  | nil (p) : Walk start stop p p ∅
  | step {p F} (w : W) (rest : Walk start stop (stop w) p F) (fresh : w ∉ F) :
      Walk start stop (start w) p (insert w F)

theorem Walk.sum {W M : Type*} {start stop : W → M} [DecidableEq W] {p q : M} {F : Finset W}
    (h : Walk start stop p q F) (χ : M → ℤ) :
    ∑ w ∈ F, (χ (start w) - χ (stop w)) = χ p - χ q := by
  induction h with
  | nil => simp
  | step w _ fresh ih => rw [sum_insert fresh,ih]; ring

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W : Type} [Fintype W] {M : Finset D} {rim : Rim B M}

/-- The crossing function of a single oriented chord.
The boundary value is taken at an interior point of each open side.
It suffices to have a locally constant integer function with the indicated
values, even without requiring a two-element range elsewhere. -/
structure Separation (A : Atlas D) (S : Set D) (p q : ↥M)
    (start stop : W → ↥M) (mid : W → D) where
  value : D → ℤ
  stable : ∀ x, A.inside x → x ∉ S → ∃ r > 0, ∀ z ∈ Metric.ball x r,
    A.inside z → z ∉ S → value z = value x
  crossing : ∀ o ∈ S, ∃ r > 0, ∀ w z, dist w o < r → dist z o < r →
    A.inside w → A.inside z → A.dev w + A.dev z = 2 * A.dev o → A.LeftAt p q w →
    value w - value z = 1
  trace : W → ℤ
  balance : ∀ χ : ↥M → ℤ, ∑ w, (χ (start w) - χ (stop w)) * trace w = χ q - χ p
  near : ∀ w, ∃ r > 0, ∀ x ∈ Metric.ball (mid w) r, A.inside x →
    value x = trace w

structure Outline (rim : Rim B M) (W : Type) [Fintype W] where
  connected : IsPreconnected {x | A.inside x}
  existsSide : Nonempty W
  start : W → ↥M
  stop : W → ↥M
  side : ∀ w, A.Arc (start w) (stop w)
  mid : W → D
  onSide : ∀ w, mid w ∈ (side w).side
  unmarked : ∀ w z, z ∈ (side w).side → z ∉ M
  label : W → ℕ
  bounded : ∀ w, label w ≤ R.n
  first : ∀ w, B.gap (label w) (start w)
  last : ∀ w, B.gap (label w) (stop w)
  only : ∀ w, ∃ r > 0, ∀ x ∈ Metric.ball (mid w) r, ∀ j, B.gap j x → j = label w
  walk : ∀ i ≤ R.n, Walk start stop (rim.original i) (rim.original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  separate : ∀ S : Set D, ∀ p q : ↥M, A.Wall S p q →
    Nonempty (Separation A S p q start stop mid)

namespace Outline
variable (H : Outline rim W)

theorem side_sum (k : ℕ) (hk : k ≤ R.n) (χ : ↥M → ℤ) :
    ∑ w : W, (χ (H.start w) - χ (H.stop w)) * (if k = H.label w then 1 else 0) =
      χ (rim.original k) - χ (rim.original (Network.nextMark R.n k)) := by
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using (H.walk k hk).sum χ

theorem total (χ : ↥M → ℤ) : ∑ w, (χ (H.start w) - χ (H.stop w)) = 0 := by
  calc
    _ = ∑ w, ∑ k ∈ range (R.n+1),
        (χ (H.start w) - χ (H.stop w)) * (if k = H.label w then 1 else 0) := by
      refine sum_congr rfl ?_
      intro w _
      rw [sum_eq_single_of_mem (H.label w) (mem_range.mpr (Nat.lt_succ_of_le (H.bounded w)))]
      · simp
      · intro k _ hne
        simp [hne]
    _ = ∑ k ∈ range (R.n+1), (χ (rim.original k) -
        χ (rim.original (Network.nextMark R.n k))) := by
      rw [sum_comm]
      exact sum_congr rfl (fun k h => H.side_sum k (Nat.le_of_lt_succ (mem_range.mp h)) χ)
    _ = 0 := by
      rw [sum_range_succ]
      have h : ∑ k ∈ range R.n, (χ (rim.original k) -
          χ (rim.original (Network.nextMark R.n k))) =
          χ (rim.original 0) - χ (rim.original R.n) := by
        rw [← sum_range_sub' (fun k => χ (rim.original k))]
        exact sum_congr rfl fun k hk => by simp [Network.nextMark,mem_range.mp hk]
      rw [h]
      simp [Network.nextMark]

end Outline
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Walk.sum
#print axioms GilbertPollak.Plane.Outline.total
