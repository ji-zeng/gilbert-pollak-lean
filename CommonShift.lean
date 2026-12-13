import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
/-
Discrete checks for the proposed Gilbert–Pollak argument.
These theorems check finite rounding and its cost estimate. The
geometric existence and connectivity assertions are separate.
-/
set_option autoImplicit false

open Finset

namespace GilbertPollak

/-- A common additive shift, with the integer output viewed in ℝ. -/
noncomputable def cut (u a : ℝ) : ℝ := ↑⌊a + u⌋

theorem cut_mono (u : ℝ) : Monotone (cut u) := by
  intro a b h
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add_left h u))

theorem cut_le (u a : ℝ) : cut u a ≤ a + u :=
  Int.floor_le _

theorem cut_lt (u a : ℝ) : a + u < cut u a + 1 :=
  Int.lt_floor_add_one _

/-- Difference of two coordinates when their shifts have been removed.
This is one of the three integer lattice coordinates after projection. -/
noncomputable def axis (u a b : ℝ) : ℝ := cut u a - cut u b

theorem axis_error (u a b : ℝ) : |(a - b) - axis u a b| < 1 := by
  unfold axis
  rw [abs_lt]
  constructor <;> linarith [cut_le u a, cut_le u b, cut_lt u a, cut_lt u b]

theorem fixed_axis (u a b : ℝ) (m : ℤ) (h : a - b = ↑m) :
    axis u a b = a - b := by
  have ha : a + u = b + u + ↑m := by linarith
  unfold axis cut
  rw [ha, Int.floor_add_intCast, Int.cast_add]
  linarith

/-- Exact averaging on the N shifts k/N using Hermite's identity. -/
theorem sum_cut (a : ℝ) (N : ℕ) :
    ∑ k ∈ range N, cut ((k : ℝ) / N) a = (↑⌊N * a⌋ : ℝ) := by
  unfold cut
  rw [← Int.cast_sum, Int.sum_floor_add_div]

private theorem sum_cut_abs_le_ordered (N : ℕ) {a b : ℝ} (h : b ≤ a) :
    (∑ k ∈ range N, |cut ((k : ℝ) / N) a - cut ((k : ℝ) / N) b|) ≤
      N * |a - b| + 1 := by
  have ha (k : ℕ) :
      |cut ((k : ℝ) / N) a - cut ((k : ℝ) / N) b| =
       cut ((k : ℝ) / N) a - cut ((k : ℝ) / N) b :=
    abs_of_nonneg (sub_nonneg.mpr (cut_mono _ h))
  simp_rw [ha, sum_sub_distrib, sum_cut, abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [Int.floor_le (N * a), Int.lt_floor_add_one (N * b)]

theorem sum_cut_abs_le (N : ℕ) (a b : ℝ) :
    (∑ k ∈ range N, |cut ((k : ℝ) / N) a - cut ((k : ℝ) / N) b|) ≤
      N * |a - b| + 1 := by
  rcases le_total b a with h | h
  · exact sum_cut_abs_le_ordered N h
  · simp_rw [abs_sub_comm a b, abs_sub_comm (cut _ a) (cut _ b)]
    exact sum_cut_abs_le_ordered N h

/-- A deterministic version of the common-shift cost argument.
Use one index per (edge, coordinate) and the edge length as its weight. -/
theorem common_shift_bound {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (M : ℝ)
    (hM : ∀ u : ℝ, 0 ≤ u → u < 1 →
      M ≤ ∑ i ∈ s, w i * |cut u (a i) - cut u (b i)|) :
    M ≤ ∑ i ∈ s, w i * |a i - b i| := by
  let D := ∑ i ∈ s, w i * |a i - b i|
  change M ≤ D
  by_contra! h
  have hd : 0 < M - D := sub_pos.mpr h
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i ∈ s, w i) / (M - D))
  have hbig := (div_lt_iff₀ hd).mp hN
  have hupper : (N : ℝ) * M ≤ N * D + ∑ i ∈ s, w i := by
    calc
      _ = ∑ _k ∈ range N, M := by simp
      _ ≤ ∑ k ∈ range N, ∑ i ∈ s,
            w i * |cut ((k : ℝ) / N) (a i) - cut ((k : ℝ) / N) (b i)| := by
        apply sum_le_sum
        intro k hk
        have hkn := mem_range.mp hk
        have hp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
        exact hM _ (by positivity) (by rw [div_lt_iff₀ hp, one_mul]; exact_mod_cast hkn)
      _ ≤ ∑ i ∈ s, w i * (N * |a i - b i| + 1) := by
        rw [sum_comm]
        apply sum_le_sum
        intro i hi
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_cut_abs_le N (a i) (b i)) (hw i hi)
      _ = _ := by
        unfold D
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
  linarith

/-- A nonzero difference of integer rounded coordinates costs at least one. -/
theorem one_le_jump {u a b : ℝ} (h : cut u a ≠ cut u b) :
    (1 : ℝ) ≤ |cut u a - cut u b| := by
  have hn : ⌊a + u⌋ ≠ ⌊b + u⌋ := fun he => h (congrArg (Int.cast : ℤ → ℝ) he)
  have hp : (0 : ℤ) < |⌊a + u⌋ - ⌊b + u⌋| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have he : (1 : ℤ) ≤ |⌊a + u⌋ - ⌊b + u⌋| := by omega
  unfold cut
  exact_mod_cast he

/-- If x and y are the high and low coordinates after subtracting the median,
the projection has squared Euclidean norm x² + y² - xy. -/
theorem hex_comparison {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    (Real.sqrt 3 / 2) * (|x| + |y|) ≤ Real.sqrt (x^2 + y^2 - x*y) := by
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  have h : 0 ≤ x^2 + y^2 - x*y := by nlinarith
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h]
  nlinarith [sq_nonneg (x + y)]

/-- A median-subtracted edge has a common middle coordinate at its
endpoints. Only the two other coordinates can produce an active edge. -/
noncomputable def activated (u a b c d : ℝ) : ℝ :=
  if cut u a = cut u b ∧ cut u c = cut u d then 0 else 1

theorem activation_le_cost (u a b c d : ℝ) :
    activated u a b c d ≤ |cut u a - cut u b| + |cut u c - cut u d| := by
  unfold activated
  split
  · positivity
  · next h =>
      by_cases h₁ : cut u a = cut u b
      · have h₂ : cut u c ≠ cut u d := fun he => h ⟨h₁, he⟩
        exact (one_le_jump h₂).trans (le_add_of_nonneg_left (abs_nonneg _))
      · exact (one_le_jump h₁).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- The metric implication used in the paper. Each edge has two pairs of lift
coordinates (a,b) and (c,d), with a nonnegative and a nonpositive difference.
Its remaining coordinate is equal at both ends. The lower bound hM is the
input from geometric connectivity, not an assertion about arbitrary graphs. -/
theorem metric_certificate {ι : Type*} (s : Finset ι) (w a b c d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : ∀ i ∈ s, 0 ≤ a i - b i)
    (hneg : ∀ i ∈ s, c i - d i ≤ 0)
    (M : ℝ) (hM : ∀ u : ℝ, 0 ≤ u → u < 1 →
      M ≤ ∑ i ∈ s, w i * activated u (a i) (b i) (c i) (d i)) :
    (Real.sqrt 3 / 2) * M ≤ ∑ i ∈ s, w i * Real.sqrt
      ((a i - b i)^2 + (c i - d i)^2 - (a i - b i) * (c i - d i)) := by
  have hw' : ∀ i ∈ s.disjSum s, 0 ≤ Sum.elim w w i := by
    rintro (i | i) hi
    · exact hw _ (inl_mem_disjSum.mp hi)
    · exact hw _ (inr_mem_disjSum.mp hi)
  have h : M ≤ ∑ i ∈ s, w i * (|a i - b i| + |c i - d i|) := by
    have H := common_shift_bound (s.disjSum s) (Sum.elim w w)
      (Sum.elim a c) (Sum.elim b d) hw' M
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib, ← mul_add] at H
    apply H
    intro u hu h1
    apply (hM u hu h1).trans
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (activation_le_cost _ _ _ _ _) (hw i hi)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt 3 / 2)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hex_comparison (hpos i hi) (hneg i hi)) (hw i hi)

end GilbertPollak

#print axioms GilbertPollak.axis_error
#print axioms GilbertPollak.fixed_axis
#print axioms GilbertPollak.common_shift_bound
#print axioms GilbertPollak.metric_certificate
