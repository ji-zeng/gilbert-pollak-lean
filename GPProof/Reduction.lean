module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UrysohnsLemma
public import Std

/-!
# Rounding, networks and reduction to full trees
-/

@[expose] public section

/-! ## audit/Target -/
section
/-!
A standalone statement in Cartesian coordinates. Only Mathlib is imported.
Every edge can be followed in either direction. A tree on P has endpoints
in P, connects P, and loses connectivity across any edge that is deleted.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollakAudit
open Finset Relation
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Network := Finset (Point × Point)

def length (F : Network) : ℝ :=
  ∑ e ∈ F, Real.sqrt ((e.1.1 - e.2.1)^2 + (e.1.2 - e.2.2)^2)

def reachable (F : Network) (x y : Point) : Prop :=
  ReflTransGen (fun u v => (u,v) ∈ F ∨ (v,u) ∈ F) x y

def connects (P : Finset Point) (F : Network) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, reachable F x y

def tree (P : Finset Point) (T : Network) : Prop :=
  T ⊆ P ×ˢ P ∧ connects P T ∧ ∀ e ∈ T, ¬ reachable (T.erase e) e.1 e.2

def Statement : Prop :=
  ∀ P : Finset Point, ∃ T : Network, tree P T ∧
    (∀ U : Network, tree P U → length T ≤ length U) ∧
    ∀ F : Network, connects P F → Real.sqrt 3 / 2 * length T ≤ length F

end GilbertPollakAudit
end
end

/-! ## TwoDirections -/
section
/-!
Two-direction separation for any coherently oriented polygon triangulation.

Vertices are numbered consecutively around the abstract polygon.
Coordinates are integral in the two row directions after translation of
the common label to zero. The area assumption concerns only individual
triangles, not arbitrary cycles. No injectivity of the development is used.
-/

set_option autoImplicit false

namespace GilbertPollak.Rows


abbrev Edges := ℕ → ℕ → Prop
abbrev Weight := ℕ → ℕ → ℤ

/-- An abstract triangulation on the interval i,...,j, including its base.
The recursion cuts off the triangle incident to the base i→j. -/
inductive Disk (D : Weight) : ℕ → ℕ → Edges → Prop
  | side (i : ℕ) : Disk D i (i+1) (fun a b => a = i ∧ b = i+1)
  | split {i k j : ℕ} {E F : Edges}
      (left : Disk D i k E) (right : Disk D k j F)
      (positive : D i j < D i k + D k j) :
      Disk D i j (fun a b => E a b ∨ F a b ∨ (a = i ∧ b = j))

variable {D z : Weight} {i k j : ℕ} {E F : Edges}

theorem Disk.lt (h : Disk D i j E) : i < j := by
  induction h with
  | side => omega
  | split _ _ _ l r => omega

theorem Disk.bounds (h : Disk D i j E) {a b : ℕ} (e : E a b) :
    i ≤ a ∧ a < b ∧ b ≤ j := by
  induction h with
  | side => omega
  | split l r _ hl hr =>
    have hik := l.lt
    have hkj := r.lt
    rcases e with e | e | e
    · have := hl e
      omega
    · have := hr e
      omega
    · omega

/-- Realizing prescribed increments z on every zero-determinant edge. -/
def Fits (D z : Weight) (E : Edges) (p : ℕ → ℤ) : Prop :=
  ∀ a b, E a b → D a b = 0 → p b - p a = z a b

def Attain (D z : Weight) (E : Edges) (i j : ℕ) (r : ℤ) : Prop :=
  ∃ p, Fits D z E p ∧ p j - p i = r

theorem join (l : Disk D i k E) (r : Disk D k j F) {s t : ℤ}
    (ls : Attain D z E i k s) (rt : Attain D z F k j t)
    (base : D i j = 0 → s + t = z i j) :
    Attain D z (fun a b => E a b ∨ F a b ∨ (a = i ∧ b = j)) i j (s+t) := by
  obtain ⟨p, hp, hs⟩ := ls
  obtain ⟨q, hq, ht⟩ := rt
  let m := fun a => if a ≤ k then p a else q a - q k + p k
  have east (a : ℕ) (ha : k ≤ a) : m a = q a - q k + p k := by
    by_cases h : a ≤ k
    · have h' : a = k := by omega
      subst a
      simp [m]
    · simp [m, h]
  have west (a : ℕ) (ha : a ≤ k) : m a = p a := by simp [m, ha]
  have total : m j - m i = s + t := by
    rw [east j (Nat.le_of_lt r.lt), west i (Nat.le_of_lt l.lt)]
    omega
  refine ⟨m, ?_, total⟩
  intro a b e h
  rcases e with e | e | ⟨rfl, rfl⟩
  · have := l.bounds e
    rw [west b (by omega), west a (by omega)]
    exact hp a b e h
  · have := r.bounds e
    rw [east b (by omega), east a (by omega)]
    have := hq a b e h
    omega
  · exact total.trans (base h)

/-- Zero-determinant edges admit arbitrary increments. If the determinant
of the base is positive, the base difference is also freely specifiable. -/
theorem flexible (h : Disk D i j E) (z : Weight) :
    (∃ s, Attain D z E i j s) ∧ (0 < D i j → ∀ s, Attain D z E i j s) := by
  induction h with
  | side a =>
    have H (s : ℤ) (hs : D a (a+1) = 0 → s = z a (a+1)) :
        Attain D z (fun b c => b = a ∧ c = a+1) a (a+1) s := by
      refine ⟨fun b => if b = a then 0 else s, ?_, by simp⟩
      intro b c e he
      rcases e with ⟨rfl, rfl⟩
      simpa using hs he
    exact ⟨⟨_, H _ (fun _ => rfl)⟩, fun h s => H s (by omega)⟩
  | @split a b c E F l r h hl hr =>
    obtain ⟨⟨x, hx⟩, pl⟩ := hl
    obtain ⟨⟨y, hy⟩, pr⟩ := hr
    let G : Edges := fun u v => E u v ∨ F u v ∨ (u = a ∧ v = c)
    have H (s : ℤ) (hs : D a c = 0 → s = z a c) (hn : 0 ≤ D a c) :
        Attain D z G a c s := by
      by_cases hp : 0 < D a b
      · have A := join l r (pl hp (s-y)) hy (by intro he; have := hs he; omega)
        rw [show s - y + y = s by omega] at A
        exact A
      · have hp' : 0 < D b c := by omega
        have A := join l r hx (pr hp' (s-x)) (by intro he; have := hs he; omega)
        rw [show x + (s-x) = s by omega] at A
        exact A
    constructor
    · by_cases he : D a c = 0
      · exact ⟨_, H _ (fun _ => rfl) (by omega)⟩
      · exact ⟨_, join l r hx hy (by intro h0; contradiction)⟩
    · exact fun hp s => H s (by omega) (by omega)

/-- Reachability along edges whose two ends lie on a particular row. -/
inductive Along (E : Edges) (X : ℕ → ℤ) (a : ℕ) : ℕ → Prop
  | start : Along E X a a
  | step {b c : ℕ} (p : Along E X a b) (e : E b c ∨ E c b)
      (hb : X b = 0) (hc : X c = 0) : Along E X a c

theorem Along.constant {X : ℕ → ℤ} {a b : ℕ} (p : Along E X a b) (f : ℕ → ℤ)
    (h : ∀ u v, E u v → X u = 0 → X v = 0 → f u = f v) : f a = f b := by
  induction p with
  | start => rfl
  | step _ e hb hc ih =>
    apply ih.trans
    rcases e with e | e
    · exact h _ _ e hb hc
    · exact (h _ _ e hc hb).symm

def det (X Y : ℕ → ℤ) (a b : ℕ) : ℤ := X a * Y b - Y a * X b

/-- Two paths on different rows through the origin cannot join the same
two distinct vertices, provided no edge develops to a point. -/
theorem two_directions {X Y : ℕ → ℤ} (T : Disk (det X Y) i j E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    {a b : ℕ} (px : Along E X a b) (py : Along E Y a b) : a = b := by
  let z : Weight := fun u v => if Y u = 0 ∧ Y v = 0 then (v : ℤ) - u else 0
  obtain ⟨_, f, hf, _⟩ := (flexible T z).1
  have hx : f a = f b := by
    apply px.constant
    intro u v e hu hv
    have hg : ¬ (Y u = 0 ∧ Y v = 0) := by
      have := hne u v e
      omega
    have hd := hf u v e (by simp [det, hu, hv])
    simp [z, hg] at hd
    omega
  have hy : f a - a = f b - b := by
    apply py.constant (fun v => f v - v)
    intro u v e hu hv
    have hd := hf u v e (by simp [det, hu, hv])
    simp [z, hu, hv] at hd
    omega
  omega

end GilbertPollak.Rows
end

/-! ## CommonShift -/
section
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
end

/-! ## LineSeparation -/
section
/-!
The scalar line argument and local persistence.
The inputs describe the traces of the initial function along straight
segments. The construction of these segments in a flat disk belongs to
the geometric part of the proof.
-/

set_option autoImplicit false
namespace GilbertPollak.Rows

variable {E : Edges} {X : ℕ → ℤ} {a b c : ℕ}

theorem Along.append (p : Along E X a b) (q : Along E X b c) : Along E X a c := by
  induction q with
  | start => exact p
  | step _ e h₁ h₂ ih => exact .step ih e h₁ h₂

theorem Along.reverse (p : Along E X a b) : Along E X b a := by
  induction p with
  | start => exact .start
  | step _ e h₁ h₂ ih => exact Along.append (.step .start e.symm h₂ h₁) ih

/-- A list of the initial gaps seen along one maximal straight line.
An interval on a tree edge may use either of its incident labels.
n is the last index of the list, so the list is never empty. -/
structure Trace (E : Edges) (X : ℕ → ℤ) where
  n : ℕ
  cell : ℕ → ℕ
  adjacent : ∀ i < n, cell i = cell (i+1) ∨ E (cell i) (cell (i+1)) ∨ E (cell (i+1)) (cell i)
  ordered : ∀ i j, i ≤ j → j ≤ n → X (cell i) ≤ X (cell j)
  small : ∀ i < n, X (cell (i+1)) ≤ X (cell i) + 1

def Trace.meets (L : Trace E X) (v : ℕ) : Prop :=
  ∃ i ≤ L.n, L.cell i = v

def centered (X : ℕ → ℤ) (m : ℤ) (v : ℕ) := X v - m

def Trace.hits (L : Trace E X) (m : ℤ) (v : ℕ) : Prop :=
  L.meets v ∧ X v = m

/-- Heights at a point and the two boundary endpoints of a line.
The inequalities are the lower supports from the initial and final
affine pieces of u₀, and the two support inequalities for u at the point.
The positive distances are measured from that point toward each end. -/
def Trace.supports (L : Trace E X) (s : ℝ) : Prop :=
  ∃ l r A B low high : ℝ, 0 < l ∧ 0 < r ∧ low ≤ high ∧
    A + (X (L.cell 0) : ℝ) * l ≤ low ∧
    B - (X (L.cell L.n) : ℝ) * r ≤ low ∧
    high - s * l ≤ A ∧ high + s * r ≤ B

theorem Trace.bracket {L : Trace E X} {s : ℝ} {m : ℤ}
    (h : L.supports s) (hs : |s - m| < 1) :
    X (L.cell 0) ≤ m ∧ m ≤ X (L.cell L.n) := by
  obtain ⟨l, r, A, B, low, high, hl, hr, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
  have ha : (X (L.cell 0) : ℝ) ≤ s :=
    le_of_mul_le_mul_right (by linarith) hl
  have hb : s ≤ (X (L.cell L.n) : ℝ) :=
    le_of_mul_le_mul_right (by linarith) hr
  have hf : (X (L.cell 0) : ℝ) < (m : ℝ) + 1 := by linarith
  have hg : (m : ℝ) < (X (L.cell L.n) : ℝ) + 1 := by linarith
  have hf' : X (L.cell 0) < m + 1 := by exact_mod_cast hf
  have hg' : m < X (L.cell L.n) + 1 := by exact_mod_cast hg
  omega

theorem Trace.has_hit {L : Trace E X} {s : ℝ} {m : ℤ}
    (h : L.supports s) (hs : |s - m| < 1) : ∃ v, L.hits m v := by
  obtain ⟨hl, hr⟩ := Trace.bracket h hs
  have H (j : ℕ) (hj : j ≤ L.n) (hm : m ≤ X (L.cell j)) : ∃ v, L.hits m v := by
    induction j with
    | zero => exact ⟨_, ⟨0, hj, rfl⟩, by omega⟩
    | succ j ih =>
      by_cases h' : m ≤ X (L.cell j)
      · exact ih (by omega) h'
      · have := L.small j (by omega)
        exact ⟨_, ⟨j+1, hj, rfl⟩, by omega⟩
  exact H L.n le_rfl hr

private theorem Trace.forward {L : Trace E X} {m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.n)
    (hi0 : X (L.cell i) = m) (hj0 : X (L.cell j) = m) :
    Along E (centered X m) (L.cell i) (L.cell j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .start
  | succ j hij ih =>
    have h₁ := L.ordered i j hij (by omega)
    have h₂ := L.ordered j (j+1) (by omega) hj
    have hz : X (L.cell j) = m := by omega
    have p := ih (by omega) hz
    rcases L.adjacent j (by omega) with he | he
    · rwa [← he]
    · exact .step p he (by simp [centered, hz]) (by simp [centered, hj0])

theorem Trace.same_row {L : Trace E X} {m : ℤ}
    (ha : L.hits m a) (hb : L.hits m b) : Along E (centered X m) a b := by
  obtain ⟨⟨i, hi, rfl⟩, hia⟩ := ha
  obtain ⟨⟨j, hj, rfl⟩, hjb⟩ := hb
  rcases le_total i j with h | h
  · exact Trace.forward h hj hia hjb
  · exact (Trace.forward h hi hjb hia).reverse

/-- Local constancy on the real line, in just the form used below.
The schedules used on a path are extended constantly past its ends. -/
private theorem across_unit {P : ℝ → Prop} (h0 : P 0)
    (hc : ∀ t, ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d → (P s ↔ P t)) : P 1 := by
  let S := {t : ℝ | t ≤ 1 ∧ P t}
  have Sne : S.Nonempty := ⟨0, zero_le_one, h0⟩
  have Sup : ∀ t ∈ S, t ≤ (1 : ℝ) := fun _ h => h.1
  have bound : BddAbove S := ⟨1, Sup⟩
  have hsup := csSup_le Sne Sup
  obtain ⟨d, hd, hc'⟩ := hc (sSup S)
  obtain ⟨a, ha, hal⟩ := exists_lt_of_lt_csSup Sne (show sSup S - d < sSup S by linarith)
  have hau := le_csSup bound ha
  have hP := (hc' a (by rw [abs_lt]; constructor <;> linarith)).mp ha.2
  by_cases he : sSup S = 1
  · rwa [← he]
  · have hlt' := lt_of_le_of_ne hsup he
    let e := min (d / 2) ((1 - sSup S) / 2)
    have hpos : 0 < e := lt_min (by linarith) (by linarith)
    have hlt : e ≤ d / 2 := min_le_left _ _
    have hhi : e ≤ (1 - sSup S) / 2 := min_le_right _ _
    have ht : sSup S + e ∈ S :=
      ⟨by linarith, (hc' _ (by rw [abs_lt]; constructor <;> linarith)).mpr hP⟩
    have := le_csSup bound ht
    linarith

/-- Persistence supplied by translating a compact interior subsegment.
Only a move across one parallel tree edge is allowed, and it has to
preserve the unshifted integer index. -/
def Stable (L : ℝ → Trace E X) : Prop :=
  ∀ t v, (L t).meets v → ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d →
    ∃ w, (L s).meets w ∧ X w = X v ∧ (v = w ∨ E v w ∨ E w v)

/-- Algebraic and continuity part of the straight-line separation lemma. -/
theorem line_separation {L : ℝ → Trace E X} {m : ℤ}
    (h : ∀ t, ∃ s, (L t).supports s ∧ |s - m| < 1)
    (hs : Stable L) (ha : (L 0).hits m a) (hb : (L 1).hits m b) :
    Along E (centered X m) a b := by
  let P (t : ℝ) := ∃ v, (L t).hits m v ∧ Along E (centered X m) a v
  have P0 : P 0 := ⟨a, ha, .start⟩
  have hc : ∀ t, ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d → (P s ↔ P t) := by
    intro t
    obtain ⟨r, hr, hm⟩ := h t
    obtain ⟨v, hv⟩ := Trace.has_hit hr hm
    obtain ⟨d, hd, hst⟩ := hs t v hv.1
    refine ⟨d, hd, ?_⟩
    intro s hdt
    obtain ⟨w, hw, hEq, he⟩ := hst s hdt
    have hw' : (L s).hits m w := ⟨hw, hEq.trans hv.2⟩
    have step : Along E (centered X m) v w := by
      rcases he with he | he
      · rw [he]; exact .start
      · exact .step .start he (by simp [centered, hv.2]) (by simp [centered, hw'.2])
    constructor
    · rintro ⟨k, hk, p⟩
      exact ⟨v, hv, (p.append (Trace.same_row hk hw')).append step.reverse⟩
    · rintro ⟨k, hk, p⟩
      exact ⟨w, hw', (p.append (Trace.same_row hk hv)).append step⟩
  obtain ⟨v, hv, p⟩ := across_unit P0 hc
  exact p.append (Trace.same_row hv hb)

end GilbertPollak.Rows
end

/-! ## Connectivity -/
section
/-!
Interface between the traces in the physical disk and the triangulated
disk of forces. Each scalar coordinate has its own family of traces.
This module is conditional on the explicitly stated geometric interface.
-/
set_option autoImplicit false

namespace GilbertPollak.Rows
variable {E : Edges} {X Y : ℕ → ℤ} {i j : ℕ}

theorem translate (T : Disk (det X Y) i j E) (x y : ℤ) :
    Disk (det (centered X x) (centered Y y)) i j E := by
  induction T with
  | side => exact .side _
  | @split a b c _ _ _ _ hp hl hr =>
    apply Disk.split hl hr
    simp only [det, centered] at *
    linarith

variable {V : Type*} {adj : V → V → Prop} {ext : V → ℕ → Prop}
    {s : V → ℝ}

/-- The traces at dual nodes and along a physical path for each dual edge.
An exterior leaf with gap i is represented by a one-cell trace at i.
A transition uses a support from either of the two incident faces.
No claim of existence is made in this definition. -/
structure Sweep (E : Edges) (X : ℕ → ℤ) (adj : V → V → Prop)
    (ext : V → ℕ → Prop) (s : V → ℝ) where
  trace : V → Trace E X
  node : ∀ f, (trace f).supports (s f)
  outside : ∀ f i, ext f i → ∀ v, (trace f).meets v → v = i
  bridge : ∀ f g, adj f g → ∃ p : ℝ → Trace E X,
    p 0 = trace f ∧ p 1 = trace g ∧ Stable p ∧
    ∀ t, (p t).supports (s f) ∨ (p t).supports (s g)

/-- A node with a rounded scalar value has a witness on that row, which
propagates along any dual edge whose endpoint values agree. -/
theorem witnesses (S : Sweep E X adj ext s) (r : V → ℤ)
    (herr : ∀ f, |s f - r f| < 1) :
    ∃ a : V → ℕ, (∀ f, X (a f) = r f) ∧
    (∀ f i, ext f i → a f = i) ∧
    (∀ f g, adj f g → r f = r g → Along E (centered X (r f)) (a f) (a g)) := by
  have H (f : V) := Trace.has_hit (S.node f) (herr f)
  let a (f : V) := Classical.choose (H f)
  have ha (f : V) : (S.trace f).hits (r f) (a f) := Classical.choose_spec (H f)
  refine ⟨a, fun f => (ha f).2, fun f i hi => S.outside f i hi _ (ha f).1, ?_⟩
  intro f g e he
  obtain ⟨p, hp, hq, hs, hb⟩ := S.bridge f g e
  apply line_separation _ hs
  · rw [hp]
    exact ha f
  · rw [hq, he]
    exact ha g
  · intro t
    rcases hb t with h | h
    · exact ⟨s f, h, herr f⟩
    · exact ⟨s g, h, he.symm ▸ herr g⟩

def Matches (E : Edges) (X : ℕ → ℤ) (i a : ℕ) : Prop :=
  X a = X i ∧ Along E (centered X (X i)) i a

private theorem agrees {a b k : ℕ} {m : ℤ}
    (ha : X a = m) (hb : X b = m) (h : Along E (centered X m) a b) :
    Matches E X k a ↔ Matches E X k b := by
  constructor
  · rintro ⟨he, p⟩
    have hm : m = X k := ha.symm.trans he
    rw [hm] at h
    exact ⟨hb.trans hm, p.append h⟩
  · rintro ⟨he, p⟩
    have hm : m = X k := hb.symm.trans he
    rw [hm] at h
    exact ⟨ha.trans hm, p.append h.reverse⟩

/-- A scalar function on the split dual that singles out exactly one
boundary gap and is constant on all edges with unchanged rounded pair. -/
theorem distinguish {t : V → ℝ} (T : Disk (det X Y) i j E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X adj ext s) (sy : Sweep E Y adj ext t)
    (r u : V → ℤ)
    (hx : ∀ f, |s f - r f| < 1) (hy : ∀ f, |t f - u f| < 1)
    (k : ℕ) :
    ∃ ψ : V → ℤ, (∀ f b, ext f b → ψ f = if k = b then 1 else 0) ∧
      (∀ f g, adj f g → r f = r g → u f = u g → ψ f = ψ g) := by
  classical
  obtain ⟨a, ha, ea, pa⟩ := witnesses sx r hx
  obtain ⟨b, hb, eb, pb⟩ := witnesses sy u hy
  let P (f : V) := Matches E X k (a f) ∧ Matches E Y k (b f)
  refine ⟨fun f => if P f then 1 else 0, ?_, ?_⟩
  · intro f l hl
    have H : P f ↔ k = l := by
      unfold P
      rw [ea _ _ hl, eb _ _ hl]
      constructor
      · rintro ⟨⟨_, px⟩, ⟨_, py⟩⟩
        apply two_directions (translate T (X k) (Y k)) _ px py
        intro a b e
        have := hne a b e
        simp only [centered]
        omega
      · rintro rfl
        exact ⟨⟨rfl, .start⟩, ⟨rfl, .start⟩⟩
    simp only [H]
  · intro f g e hr hu
    have H : P f ↔ P g := and_congr
      (agrees (ha f) ((ha g).trans hr.symm) (pa f g e hr))
      (agrees (hb f) ((hb g).trans hu.symm) (pb f g e hu))
    simp only [H]

end GilbertPollak.Rows
end

/-! ## Certificate -/
section
/-!
Cost theorem for the abstract data produced by the geometric proof.
Existence of these data for an arbitrary Steiner tree is not formalized.
-/
set_option autoImplicit false

open Finset
namespace GilbertPollak
open Rows

variable {V A I : Type*} {n : ℕ}

/-- A finite collection of oriented primal edges with dual nodes on the two
sides. All copies of terminals are separate elements of A. Original marks
are given by original 0, ..., original n in contour order. -/
structure Network (V A I : Type*) (n : ℕ) where
  edges : Finset I
  source : I → A
  target : I → A
  left : I → V
  right : I → V
  original : ℕ → A
  exterior : V → ℕ → Prop
  length : I → ℝ
  nonnegative : ∀ e ∈ edges, 0 ≤ length e

namespace Network
variable (G : Network V A I n)

def adjacent (f g : V) : Prop :=
  ∃ e ∈ G.edges, G.left e = f ∧ G.right e = g

def nextMark (n i : ℕ) : ℕ := if i < n then i+1 else 0

/-- Incidence identity. On a polygon dissection this is just telescoping:
all inner face sums vanish, and the exposed arc from k to its successor
retains its two endpoint terms. It is required for every coloring and
every potential with the indicated exterior values. -/
def Stokes : Prop :=
  ∀ k ≤ n, ∀ χ : A → ℤ, ∀ ψ : V → ℤ,
    (∀ f j, G.exterior f j → ψ f = if k = j then 1 else 0) →
    ∑ e ∈ G.edges, (χ (G.source e) - χ (G.target e)) *
      (ψ (G.left e) - ψ (G.right e)) =
      χ (G.original (nextMark n k)) - χ (G.original k)

/-- Cut characterization of a subgraph connecting all originals.
Integer-valued colors are constant on every component. -/
def Connects (h : I → ℝ) : Prop :=
  ∀ χ : A → ℤ, (∀ e ∈ G.edges, h e ≠ 0 → χ (G.source e) = χ (G.target e)) →
  ∀ k ≤ n, χ (G.original k) = χ (G.original 0)

/-- The only minimum-spanning-tree property needed below. -/
def CostLowerBound (M : ℝ) : Prop :=
  ∀ h : I → ℝ, (∀ e ∈ G.edges, h e = 0 ∨ h e = 1) → G.Connects h →
      M ≤ ∑ e ∈ G.edges, G.length e * h e

end Network

abbrev Lift (V : Type*) := V → Fin 3 → ℝ

noncomputable def coord (Z : Lift V) (i : Fin 3) (f : V) : ℝ := Z f i - Z f 2

noncomputable def rounded (Z : Lift V) (i : Fin 3) (u : ℝ) (f : V) : ℤ :=
  ⌊Z f i + u⌋ - ⌊Z f 2 + u⌋

theorem rounding_error (Z : Lift V) (i : Fin 3) (u : ℝ) (f : V) :
    |coord Z i f - (rounded Z i u f : ℝ)| < 1 := by
  unfold coord rounded
  rw [Int.cast_sub]
  exact axis_error u (Z f i) (Z f 2)

/-- As in a median-minimizing lift, each edge has a high, low and
unchanged coordinate. Their order may differ from one edge to another. -/
structure Sorted (G : Network V A I n) (Z : Lift V) where
  hi : I → Fin 3
  lo : I → Fin 3
  pos : ∀ e ∈ G.edges, 0 ≤ Z (G.left e) (hi e) - Z (G.right e) (hi e)
  neg : ∀ e ∈ G.edges, Z (G.left e) (lo e) - Z (G.right e) (lo e) ≤ 0
  rest : ∀ e ∈ G.edges, ∀ i, i = hi e ∨ i = lo e ∨ Z (G.left e) i = Z (G.right e) i

variable {G : Network V A I n} {Z : Lift V}

namespace Sorted
variable (B : Sorted G Z)

def highL (e : I) := Z (G.left e) (B.hi e)
def highR (e : I) := Z (G.right e) (B.hi e)
def lowL (e : I) := Z (G.left e) (B.lo e)
def lowR (e : I) := Z (G.right e) (B.lo e)

noncomputable def flag (u : ℝ) (e : I) :=
  activated u (B.highL e) (B.highR e) (B.lowL e) (B.lowR e)

noncomputable def forceCost : ℝ :=
  ∑ e ∈ G.edges, G.length e * Real.sqrt
    ((B.highL e - B.highR e)^2 + (B.lowL e - B.lowR e)^2 -
        (B.highL e - B.highR e) * (B.lowL e - B.lowR e))

theorem flag_binary (u : ℝ) (e : I) : B.flag u e = 0 ∨ B.flag u e = 1 := by
  unfold flag activated
  split <;> simp

theorem inactive {e : I} (he : e ∈ G.edges) {u : ℝ} (h : B.flag u e = 0) :
    ∀ i, rounded Z i u (G.left e) = rounded Z i u (G.right e) := by
  unfold flag activated at h
  split at h
  · next H =>
      have hall (i : Fin 3) : cut u (Z (G.left e) i) = cut u (Z (G.right e) i) := by
        rcases B.rest e he i with hh | hl | hh
        · rw [hh]; exact H.1
        · rw [hl]; exact H.2
        · rw [hh]
      have hfloor (i : Fin 3) : ⌊Z (G.left e) i + u⌋ = ⌊Z (G.right e) i + u⌋ := by
        exact Int.cast_injective (α := ℝ) (hall i)
      intro i
      unfold rounded
      rw [hfloor i, hfloor 2]
  · norm_num at h

end Sorted

/-- The non-geometric conclusion. The line schedules give distinguishing
dual functions. Telescoping against a component coloring then proves that
the active edges connect the originals before any copies are identified. -/
theorem connected_flags {E : Edges} {X Y : ℕ → ℤ}
    (T : Disk (det X Y) 0 n E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X G.adjacent G.exterior (coord Z 0))
    (sy : Sweep E Y G.adjacent G.exterior (coord Z 1))
    (hs : G.Stokes) (B : Sorted G Z) (u : ℝ) :
    G.Connects (B.flag u) := by
  intro χ hχ
  have step (k : ℕ) (hk : k < n) :
      χ (G.original (k+1)) = χ (G.original k) := by
    obtain ⟨ψ, hp, hc⟩ := distinguish T hne sx sy
      (rounded Z 0 u) (rounded Z 1 u) (rounding_error Z 0 u) (rounding_error Z 1 u) k
    have H := hs k (Nat.le_of_lt hk) χ ψ hp
    simp only [Network.nextMark, hk, ↓reduceIte] at H
    apply sub_eq_zero.mp
    rw [← H]
    apply sum_eq_zero
    intro e he
    by_cases h : B.flag u e = 0
    · have h' := B.inactive he h
      have ha : G.adjacent (G.left e) (G.right e) := ⟨e, he, rfl, rfl⟩
      rw [hc _ _ ha (h' 0) (h' 1), sub_self, mul_zero]
    · rw [hχ e he h, sub_self, zero_mul]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => exact (step k hk).trans (ih (by omega))

/-- Conditional cost theorem. The hypotheses are all displayed.
In particular the geometric construction of the disk, the envelope,
the support and stability of each trace, the incidence identity, the
choice of lifts and the equilibrium work identity must be supplied. -/
theorem network_certificate {E : Edges} {X Y : ℕ → ℤ}
    (T : Disk (det X Y) 0 n E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X G.adjacent G.exterior (coord Z 0))
    (sy : Sweep E Y G.adjacent G.exterior (coord Z 1))
    (hs : G.Stokes) (B : Sorted G Z) {M : ℝ} (hM : G.CostLowerBound M) :
    (Real.sqrt 3 / 2) * M ≤ B.forceCost := by
  apply metric_certificate G.edges G.length B.highL B.highR B.lowL B.lowR
    G.nonnegative B.pos B.neg M
  intro u _ _
  exact hM (B.flag u) (fun e _ => B.flag_binary u e)
    (connected_flags T hne sx sy hs B u)

end GilbertPollak
end

/-! ## Plane -/
section
/-!
The geometric problem in the ordinary Euclidean plane ℂ.
A graph is a finite collection of pairs, read as undirected segments.
Opposite orientations can both occur. Each occurrence pays its own length.
Connectivity asks that every integer coloring constant on the edges is
constant on the terminals. This is equivalent to joining them by paths.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
abbrev Graph := Finset (ℂ × ℂ)

def Joins (P : Finset ℂ) (F : Graph) : Prop :=
  ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) →
    ∀ x ∈ P, ∀ y ∈ P, c x = c y

def len (F : Graph) : ℝ := ∑ e ∈ F, dist e.1 e.2

def costs (P : Finset ℂ) : Set ℝ :=
  {l | ∃ F : Graph, Joins P F ∧ l = len F}

def terminalCosts (P : Finset ℂ) : Set ℝ :=
  {l | ∃ F : Graph, F ⊆ P ×ˢ P ∧ Joins P F ∧ l = len F}

def steiner (P : Finset ℂ) : ℝ := sInf (costs P)
def mst (P : Finset ℂ) : ℝ := sInf (terminalCosts P)
def rho : ℝ := Real.sqrt 3 / 2
def Conjecture : Prop := ∀ P : Finset ℂ, rho * mst P ≤ steiner P

variable {P Q : Finset ℂ} {F H : Graph}

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem rho_le : rho ≤ 1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem len_nonneg (F : Graph) : 0 ≤ len F :=
  sum_nonneg fun _ _ => dist_nonneg

theorem len_mono (h : F ⊆ H) : len F ≤ len H :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => dist_nonneg)

theorem len_union (F H : Graph) : len (F ∪ H) ≤ len F + len H := by
  have ha : len (F ∪ H) + len (F ∩ H) = len F + len H :=
    by unfold len; exact sum_union_inter
  exact (le_add_of_nonneg_right (len_nonneg _)).trans_eq ha

theorem complete_joins (P : Finset ℂ) : Joins P (P ×ˢ P) := by
  intro c hc x hx y hy
  exact hc (x,y) (mem_product.mpr ⟨hx,hy⟩)

theorem costs_nonempty (P : Finset ℂ) : (costs P).Nonempty :=
  ⟨_, _, complete_joins P, rfl⟩

theorem costs_bdd (P : Finset ℂ) : BddBelow (costs P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, _, rfl⟩
  exact len_nonneg F

theorem terminal_bdd (P : Finset ℂ) : BddBelow (terminalCosts P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, _, _, rfl⟩
  exact len_nonneg F

theorem steiner_le (h : Joins P F) : steiner P ≤ len F :=
  csInf_le (costs_bdd P) ⟨F, h, rfl⟩

theorem mst_le (hs : F ⊆ P ×ˢ P) (h : Joins P F) : mst P ≤ len F :=
  csInf_le (terminal_bdd P) ⟨F, hs, h, rfl⟩

theorem steiner_nonneg (P : Finset ℂ) : 0 ≤ steiner P := by
  apply le_csInf (costs_nonempty P)
  rintro _ ⟨F, _, rfl⟩
  exact len_nonneg F

theorem mst_attained (P : Finset ℂ) :
    ∃ F : Graph, F ⊆ P ×ˢ P ∧ Joins P F ∧ len F = mst P := by
  let choices := (P ×ˢ P).powerset.filter (Joins P)
  have nonempty : choices.Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), complete_joins P⟩⟩
  obtain ⟨F, hf, hmin⟩ := exists_min_image choices len nonempty
  obtain ⟨hf',hj⟩ := mem_filter.mp hf
  have hs := mem_powerset.mp hf'
  refine ⟨F, hs, hj, le_antisymm ?_ (mst_le hs hj)⟩
  apply le_csInf (show (terminalCosts P).Nonempty from ⟨_, F, hs, hj, rfl⟩)
  rintro _ ⟨G, hg, hgj, rfl⟩
  exact hmin G (mem_filter.mpr ⟨mem_powerset.mpr hg,hgj⟩)

theorem steiner_le_mst (P : Finset ℂ) : steiner P ≤ mst P := by
  obtain ⟨_, _, hj, hlen⟩ := mst_attained P
  exact (steiner_le hj).trans_eq hlen

theorem mst_nonneg (P : Finset ℂ) : 0 ≤ mst P :=
  (steiner_nonneg P).trans (steiner_le_mst P)

theorem mst_union {a : ℂ} (ha : a ∈ P) (ha' : a ∈ Q) :
    mst (P ∪ Q) ≤ mst P + mst Q := by
  obtain ⟨F, hf, hj, he⟩ := mst_attained P
  obtain ⟨G, hg, hk, he'⟩ := mst_attained Q
  rw [← he, ← he']
  refine le_trans (mst_le (F := F ∪ G) ?_ ?_) (len_union F G)
  · intro e h
    rcases mem_union.mp h with h | h
    · obtain ⟨a,b⟩ := mem_product.mp (hf h)
      exact mem_product.mpr ⟨mem_union_left _ a, mem_union_left _ b⟩
    · obtain ⟨a,b⟩ := mem_product.mp (hg h)
      exact mem_product.mpr ⟨mem_union_right _ a, mem_union_right _ b⟩
  · intro c hc x hx y hy
    have same (w : ℂ) (hw : w ∈ P ∪ Q) : c w = c a := by
      rcases mem_union.mp hw with h | h
      · exact hj c (fun e he => hc e (mem_union_left _ he)) _ h _ ha
      · exact hk c (fun e he => hc e (mem_union_right _ he)) _ h _ ha'
    exact (same x hx).trans (same y hy).symm

theorem conjecture_iff : Conjecture ↔
    ∀ (P : Finset ℂ) (F : Graph), Joins P F → rho * mst P ≤ len F := by
  constructor
  · exact fun h P _ hj => (h P).trans (steiner_le hj)
  · intro h P
    apply le_csInf (costs_nonempty P)
    rintro _ ⟨F, hj, rfl⟩
    exact h P F hj

theorem len_image_le {I : Type*} (s : Finset I) (f : I → ℂ × ℂ) :
    len (s.image f) ≤ ∑ e ∈ s, dist (f e).1 (f e).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len]
  | @insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left dist_nonneg)
    · unfold len at *
      rw [sum_insert h]
      exact add_le_add_right ih _

/-- All boundary marks have terminal positions. Only original marks
must be connected before equal positions are identified. -/
structure Realization {V A I : Type*} {n : ℕ} (G : Network V A I n)
    (P : Finset ℂ) where
  p : A → ℂ
  mem : ∀ a, p a ∈ P
  covers : ∀ x ∈ P, ∃ i ≤ n, p (G.original i) = x
  length : ∀ e ∈ G.edges, G.length e = dist (p (G.source e)) (p (G.target e))

theorem Realization.lower {V A I : Type*} {n : ℕ} {G : Network V A I n}
    (R : Realization G P) : G.CostLowerBound (mst P) := by
  classical
  intro h binary con
  let f (e : I) := (R.p (G.source e), R.p (G.target e))
  let J := G.edges.filter fun e => h e ≠ 0
  have hs : J.image f ⊆ P ×ˢ P := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨R.mem _, R.mem _⟩
  have hj : Joins P (J.image f) := by
    intro c hc x hx y hy
    have he (e) (ha : e ∈ G.edges) (hb : h e ≠ 0) :
        (c ∘ R.p) (G.source e) = (c ∘ R.p) (G.target e) :=
      hc (f e) (mem_image_of_mem f (mem_filter.mpr ⟨ha,hb⟩))
    obtain ⟨i,hi,rfl⟩ := R.covers x hx
    obtain ⟨j,hj,rfl⟩ := R.covers y hy
    exact (con _ he i hi).trans (con _ he j hj).symm
  refine (mst_le hs hj).trans ((len_image_le J f).trans ?_)
  unfold J
  rw [Finset.sum_filter]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro e he
  rcases binary e he with h0 | h1
  · simp [h0]
  · simp [h1, f, R.length e he]

end GilbertPollak.Plane
end
end

/-! ## Fermat -/
section
/-!
Local geometry of a minimizing junction in the complex plane.
The competitor in open_angle moves two incident branches to a new point
and pays for the additional segment back to the old junction.
-/
set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane

/-- Direction of the segment from a to b, normalized when a and b differ. -/
def ray (a b : ℂ) : ℂ := (b - a) / (↑(dist a b) : ℂ)

theorem ray_norm {a b : ℂ} (h : a ≠ b) : ‖ray a b‖ = 1 := by
  have hd : 0 < dist a b := dist_pos.mpr h
  have he : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [ray, Complex.norm_div, Complex.norm_of_nonneg hd.le, he, div_self hd.ne']

/-- Squared length of one branch after moving along the sum of the two rays. -/
private theorem shifted_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t d : ℝ) :
    ‖(t : ℂ) * (u + v) - (d : ℂ) * u‖^2 = d^2 + t * (t - d) * ‖u + v‖^2 := by
  calc
    _ = d * (d - t) * ‖u‖^2 + t * d * ‖v‖^2 + t * (t - d) * ‖u + v‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = _ := by rw [hu, hv]; ring

/-- Bound the new length by the tangent estimate for the square root.
The error term is explicitly quadratic in the displacement parameter. -/
private theorem shifted_bound {o a v : ℂ} (ha : o ≠ a) (hv : ‖v‖ = 1) (t : ℝ) :
    dist (o + (t : ℂ) * (ray o a + v)) a ≤
      dist o a - t * ‖ray o a + v‖^2 / 2 +
        t^2 * (‖ray o a + v‖^2 / (2 * dist o a)) := by
  have hd : 0 < dist o a := dist_pos.mpr ha
  have hn : (↑(dist o a) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (↑(dist o a) : ℂ) * ray o a = a - o := mul_div_cancel₀ _ hn
  have he : dist (o + (t : ℂ) * (ray o a + v)) a =
      ‖(t : ℂ) * (ray o a + v) - (↑(dist o a) : ℂ) * ray o a‖ := by
    rw [dist_eq_norm, hr]
    congr 1
    ring
  have hs : dist (o + (t : ℂ) * (ray o a + v)) a ^ 2 =
      (dist o a)^2 + t * (t - dist o a) * ‖ray o a + v‖^2 := by
    rw [he, shifted_sq (ray_norm ha) hv]
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [hs, sq_nonneg (dist (o + (t : ℂ) * (ray o a + v)) a - dist o a)]

private theorem small_parameter (p q : ℝ) (h : ∀ t : ℝ, 0 < t → p ≤ t * q) :
    p ≤ 0 := by
  by_contra! hp
  rcases le_or_gt q 0 with hq | hq
  · linarith only [h 1 zero_lt_one, hp, hq]
  · have ht := h ((p / 2) / q) (by positivity)
    rw [div_mul_cancel₀ _ hq.ne'] at ht
    linarith only [hp, ht]

/-- If no such competitor shortens the network, the angle between the
two branches is at least 120 degrees, expressed as a norm inequality. -/
theorem open_angle {o a b : ℂ} (ha : o ≠ a) (hb : o ≠ b)
    (hmin : ∀ x : ℂ, dist o a + dist o b ≤ dist x a + dist x b + dist o x) :
    ‖ray o a + ray o b‖ ≤ 1 := by
  let S := ‖ray o a + ray o b‖
  have h : S^2 - S ≤ 0 := by
    apply small_parameter _ (S^2 / (2 * dist o a) + S^2 / (2 * dist o b))
    intro t ht
    have h₁ := shifted_bound ha (ray_norm hb) t
    have h₂ := shifted_bound hb (ray_norm ha) t
    rw [add_comm (ray o b) (ray o a)] at h₂
    have hm := hmin (o + (t : ℂ) * (ray o a + ray o b))
    have he : dist o (o + (t : ℂ) * (ray o a + ray o b)) = t * S := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.le]
    rw [he] at hm
    apply (mul_le_mul_iff_right₀ ht).mp
    dsimp only [S] at hm ⊢
    linarith only [h₁, h₂, hm]
  change S ≤ 1
  linarith only [h, sq_nonneg (S - 1)]

private theorem sq_pair {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖x‖^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2

/-- A fourth unit direction cannot satisfy all six angle conditions. -/
theorem four_impossible {w x y z : ℂ}
    (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖w+x‖ ≤ 1) (h2 : ‖w+y‖ ≤ 1) (h3 : ‖w+z‖ ≤ 1)
    (h4 : ‖x+y‖ ≤ 1) (h5 : ‖x+z‖ ≤ 1) (h6 : ‖y+z‖ ≤ 1) : False := by
  have hs : ‖w+x+y+z‖^2 + 2 * (‖w‖^2 + ‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
      ‖w+x‖^2 + ‖w+y‖^2 + ‖w+z‖^2 + ‖x+y‖^2 + ‖x+z‖^2 + ‖y+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [hw, hx, hy, hz] at hs
  linarith only [hs, sq_nonneg ‖w+x+y+z‖, sq_pair h1, sq_pair h2, sq_pair h3,
    sq_pair h4, sq_pair h5, sq_pair h6]

/-- Three unit directions satisfying all pairwise angle conditions balance. -/
theorem three_balance {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖x+y‖ ≤ 1) (h2 : ‖x+z‖ ≤ 1) (h3 : ‖y+z‖ ≤ 1) : x+y+z = 0 := by
  have hs : ‖x+y+z‖^2 + (‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
      ‖x+y‖^2 + ‖x+z‖^2 + ‖y+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [hx, hy, hz] at hs
  apply norm_eq_zero.mp
  apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
  linarith only [hs, sq_nonneg ‖x+y+z‖, sq_pair h1, sq_pair h2, sq_pair h3]

end GilbertPollak.Plane
end
end

/-! ## Branches -/
section
/-!
A branch starts at an anchor and reaches a nonempty finite set of leaves.
A split pays for one shared segment, then two subbranches. Zero lengths
are allowed. These statements require neither general position nor the
existence of a minimizing Steiner tree.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

inductive Branch : ℂ → Finset ℂ → ℝ → Prop
  | tip (a b : ℂ) : Branch a {b} (dist a b)
  | fork {P Q : Finset ℂ} {l r : ℝ} (a b : ℂ)
      (left : Branch b P l) (right : Branch b Q r)
      (apart : Disjoint P Q) : Branch a (P ∪ Q) (dist a b + l + r)

variable {a b : ℂ} {P Q : Finset ℂ} {l r : ℝ} {F : Graph}

theorem Branch.nonempty (t : Branch a P l) : P.Nonempty := by
  induction t with
  | tip => exact singleton_nonempty _
  | fork _ _ _ _ _ ih _ => exact ih.mono subset_union_left

theorem Branch.extend (a : ℂ) (t : Branch b P l) :
    ∃ r, Branch a P r ∧ r ≤ dist a b + l := by
  cases t with
  | tip x y => exact ⟨_, .tip _ _, dist_triangle _ _ _⟩
  | fork x y tl tr h =>
    exact ⟨_, .fork a y tl tr h, by linarith [dist_triangle a b y]⟩

theorem joins_at : Joins (insert a P) F ↔
    ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) → ∀ x ∈ P, c x = c a := by
  constructor
  · intro j c hc x hx
    exact j c hc x (mem_insert_of_mem hx) a (mem_insert_self _ _)
  · intro h c hc x hx y hy
    have H (w : ℂ) (hw : w ∈ insert a P) : c w = c a := by
      rcases mem_insert.mp hw with rfl | hw
      · rfl
      · exact h c hc _ hw
    exact (H x hx).trans (H y hy).symm

theorem Branch.graph (t : Branch a P l) :
    ∃ F, Joins (insert a P) F ∧ len F ≤ l := by
  induction t with
  | tip x y =>
    refine ⟨{(x,y)}, joins_at.mpr ?_, by simp [len]⟩
    intro c hc w hw
    have hw' := mem_singleton.mp hw
    subst w
    exact (hc (x,y) (mem_singleton_self _)).symm
  | fork x y tl tr h ih il =>
    obtain ⟨F,hF,leF⟩ := ih
    obtain ⟨G,hG,leG⟩ := il
    refine ⟨{(x,y)} ∪ (F ∪ G), joins_at.mpr ?_, ?_⟩
    · intro c hc w hw
      have hy : c y = c x := (hc (x,y) (mem_union_left _ (mem_singleton_self _))).symm
      refine Eq.trans ?_ hy
      rcases mem_union.mp hw with hw|hw
      · exact joins_at.mp hF c (fun e he => hc e (mem_union_right _ (mem_union_left _ he))) w hw
      · exact joins_at.mp hG c (fun e he => hc e (mem_union_right _ (mem_union_right _ he))) w hw
    · apply (len_union _ _).trans
      rw [show len {(x,y)} = dist x y by simp [len]]
      linarith [len_union F G]

private theorem first_edge (hj : Joins (insert a P) F) (hp : ∃ x ∈ P, x ≠ a) :
    ∃ e ∈ F, ∃ b, b ≠ a ∧ (e = (a,b) ∨ e = (b,a)) := by
  by_contra! h
  let c (x : ℂ) : ℤ := if x = a then 0 else 1
  have hc : ∀ e ∈ F, c e.1 = c e.2 := by
    rintro ⟨x,y⟩ he
    by_cases h₁ : x = a
    · subst x
      by_cases h₂ : y = a
      · simp [c,h₂]
      · exact (h _ he y h₂ |>.1 rfl).elim
    · by_cases h₂ : y = a
      · subst y
        exact (h _ he x h₁ |>.2 rfl).elim
      · simp [c,h₁,h₂]
  obtain ⟨x,hx,hxa⟩ := hp
  have hbad := joins_at.mp hj c hc x hx
  simp [c,hxa] at hbad

/-- Splitting at one edge. Distance is paid just once, even though the
anchor b can itself be one of the leaves. -/
private theorem divide (h : ∀ c : ℂ → ℤ, (∀ e ∈ F, c e.1 = c e.2) →
    c a = c b → ∀ x ∈ P, c x = c a) (hn : ¬ Joins (insert a P) F) :
    ∃ U V : Finset ℂ, ∃ K L : Graph, Disjoint U V ∧ U ∪ V = P ∧ V.Nonempty ∧
      K ⊆ F ∧ L ⊆ F ∧ len K + len L = len F ∧
      Joins (insert a U) K ∧ Joins (insert b V) L := by
  rw [joins_at] at hn
  push Not at hn
  obtain ⟨z,hz,w,hw,hwz⟩ := hn
  have hb : z b ≠ z a := fun e => hwz (h z hz e.symm w hw)
  let U := P.filter fun x => z x = z a
  let V := P.filter fun x => z x ≠ z a
  let K := F.filter fun e => z e.1 = z a
  let L := F.filter fun e => z e.1 ≠ z a
  refine ⟨U, V, K, L, ?_, ?_, ⟨w,mem_filter.mpr ⟨hw,hwz⟩⟩, filter_subset _ _,
    filter_subset _ _, ?_, joins_at.mpr ?_, joins_at.mpr ?_⟩
  · exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · exact filter_union_filter_not_eq _ _
  · unfold len K L
    exact sum_filter_add_sum_filter_not _ _ _
  · intro c hc x hx
    obtain ⟨hx, hxz⟩ := mem_filter.mp hx
    let d (y : ℂ) := if z y = z a then c y else c a
    have hd (e) (he : e ∈ F) : d e.1 = d e.2 := by
      by_cases he' : z e.1 = z a
      · have hv := hc e (mem_filter.mpr ⟨he, he'⟩)
        simp [d, ← hz e he, he', hv]
      · simp [d, ← hz e he, he']
    simpa [d,hxz] using h d hd (by simp [d,hb]) _ hx
  · intro c hc x hx
    obtain ⟨hx, hxz⟩ := mem_filter.mp hx
    let d (y : ℂ) := if z y = z a then c b else c y
    have hd (e) (he : e ∈ F) : d e.1 = d e.2 := by
      by_cases he' : z e.1 = z a
      · simp [d, ← hz e he, he']
      · have hv := hc e (mem_filter.mpr ⟨he, he'⟩)
        simp [d, ← hz e he, he', hv]
    simpa [d,hxz] using h d hd (by simp [d]) _ hx

/-- Turn any connected competitor into a rooted binary tree of no greater
length. This includes graphs with cycles, duplicates, or unused edges. -/
theorem branch_of_graph (hj : Joins (insert a P) F) (hp : P.Nonempty) :
    ∃ l, Branch a P l ∧ l ≤ len F := by
  induction F using Finset.strongInductionOn generalizing a P with
  | _ F ih =>
    by_cases h : ∃ x ∈ P, x ≠ a
    case neg =>
      push Not at h
      have ha : a ∈ P := by obtain ⟨x,hx⟩ := hp; exact h x hx ▸ hx
      have eq : P = {a} := by
        ext x
        rw [mem_singleton]
        exact ⟨h x, fun he => he.symm ▸ ha⟩
      subst P
      exact ⟨_, .tip _ _, by rw [dist_self]; exact len_nonneg _⟩
    obtain ⟨e,he,b,_,hab⟩ := first_edge hj h
    let H := F.erase e
    have hs : H ⊂ F := erase_ssubset he
    have ht : len F = dist a b + len H := by
      have m := add_sum_erase F (fun e => dist e.1 e.2) he
      have d : dist e.1 e.2 = dist a b := by rcases hab with rfl|rfl; rfl; exact dist_comm _ _
      rw [d] at m
      exact m.symm
    by_cases hk : Joins (insert a P) H
    · obtain ⟨l,t,hl⟩ := ih H hs hk hp
      exact ⟨l,t,hl.trans (len_mono hs.1)⟩
    have bridge (c : ℂ → ℤ) (hc : ∀ e ∈ H, c e.1 = c e.2) (hc' : c a = c b) :
        ∀ x ∈ P, c x = c a := by
      apply joins_at.mp hj c
      intro f hf
      by_cases hfe : f = e
      · rw [hfe]
        rcases hab with rfl|rfl
        · exact hc'
        · exact hc'.symm
      · exact hc _ (mem_erase.mpr ⟨hfe,hf⟩)
    obtain ⟨U,V,K,L,hdis,hunion,hv,hk,hl,hcost,hU,hV⟩ := divide bridge hk
    obtain ⟨r,tr,lr⟩ := ih L (Finset.ssubset_of_subset_of_ssubset hl hs) hV hv
    rw [← hunion]
    by_cases hu : U.Nonempty
    · obtain ⟨l,tl,ll⟩ := ih K (Finset.ssubset_of_subset_of_ssubset hk hs) hU hu
      obtain ⟨s,ts,ls⟩ := tr.extend a
      exact ⟨_,.fork a a tl ts hdis,by rw [dist_self]; linarith⟩
    · rw [not_nonempty_iff_eq_empty.mp hu, empty_union]
      obtain ⟨s,ts,ls⟩ := tr.extend a
      exact ⟨_,ts,by linarith [len_nonneg K]⟩

theorem Branch.ge_steiner (t : Branch a P l) : steiner (insert a P) ≤ l := by
  obtain ⟨_, hj, hl⟩ := t.graph
  exact (steiner_le hj).trans hl

theorem branch_bound (hp : P.Nonempty) (x : ℝ) :
    x ≤ steiner (insert a P) ↔ ∀ l, Branch a P l → x ≤ l := by
  constructor
  · exact fun h _ t => h.trans t.ge_steiner
  · intro h
    apply le_csInf (costs_nonempty _)
    rintro _ ⟨F, hj, rfl⟩
    obtain ⟨l,ht,hl⟩ := branch_of_graph hj hp
    exact (h _ ht).trans hl

theorem small_mst {P : Finset ℂ} (h : P.card ≤ 1) : mst P = 0 := by
  refine le_antisymm ?_ (mst_nonneg P)
  have hj : Joins P ∅ := by
    intro c _ x hx y hy
    exact congrArg c (card_le_one.mp h x hx y hy)
  simpa [len] using mst_le (empty_subset _) hj

theorem all_branches_iff : Conjecture ↔
    ∀ a P l, a ∉ P → Branch a P l → rho * mst (insert a P) ≤ l := by
  constructor
  · exact fun h a P l _ t => (h _).trans t.ge_steiner
  · intro h P
    by_cases hn : P.card ≤ 1
    · rw [small_mst hn,mul_zero]
      exact steiner_nonneg P
    have hh : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := hh
    have he : (P.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have H := (branch_bound (a := a) he (rho * mst (insert a (P.erase a)))).2
      (fun l t => h a _ l (notMem_erase _ _) t)
    rwa [insert_erase ha] at H

end GilbertPollak.Plane
end
end

/-! ## Full -/
section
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
end
end

/-! ## Arms -/
section
/-!
Expose one nonzero segment in each branch, even if its first fork is at
the anchor. This allows surgery on a pair of edges of a minimizing
network, and rules out a collapsed edge between two junctions.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b c d o : ℂ} {A B C D : Finset ℂ} {l m n r : ℝ}

def Link (a : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  ∃ F, Joins (insert a A) F ∧ len F ≤ l

theorem Branch.link (t : Branch a A l) : Link a A l := t.graph
theorem Link.lower (h : Link a A l) : steiner A ≤ l := by
  obtain ⟨G, j, le⟩ := h
  exact (steiner_le (P := A) (F := G) (fun c hc x hx y hy =>
    j c hc _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))).trans le

theorem Link.ins (h : Link a A l) : steiner (insert a A) ≤ l := by
  obtain ⟨_, j, le⟩ := h
  exact (steiner_le j).trans le

theorem Link.empty (a : ℂ) : Link a ∅ 0 :=
  ⟨∅,joins_at.mpr (by simp),by simp [len]⟩

theorem Link.self (a : ℂ) : Link a {a} 0 := by
  simpa [dist_self] using (Branch.tip a a).link

theorem Link.add (p : Link o A l) (q : Link o B r) : Link o (A ∪ B) (l+r) := by
  obtain ⟨F,j,hl⟩ := p
  obtain ⟨G,k,hr⟩ := q
  refine ⟨F ∪ G, joins_at.mpr ?_, (len_union F G).trans (add_le_add hl hr)⟩
  intro χ hχ x hx
  rcases mem_union.mp hx with hx | hx
  · exact joins_at.mp j χ (fun e he => hχ e (mem_union_left _ he)) x hx
  · exact joins_at.mp k χ (fun e he => hχ e (mem_union_right _ he)) x hx

theorem Link.extend (o : ℂ) (p : Link a A l) : Link o A (dist o a + l) := by
  obtain ⟨F,j,hl⟩ := p
  refine ⟨{(o,a)} ∪ F, joins_at.mpr ?_, (len_union _ _).trans ?_⟩
  · intro χ hχ x hx
    have H := joins_at.mp j χ (fun e he => hχ e (mem_union_right _ he)) x hx
    have he : χ o = χ a := hχ (o,a) (mem_union_left _ (mem_singleton_self _))
    exact H.trans he.symm
  · simpa [len] using add_le_add_right hl (dist o a)

def Arm (o a : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  o ≠ a ∧ ∃ P Q x y, A = P ∪ Q ∧ l = dist o a + x + y ∧
    Link a P x ∧ Link o Q y

theorem Arm.link (p : Arm o a A l) : Link o A l := by
  obtain ⟨_,P,Q,x,y,rfl,rfl,h,k⟩ := p
  exact (h.extend o).add k

theorem Arm.make (h : o ≠ a) (p : Link a A l) : Arm o a A (dist o a + l) :=
  ⟨h, A, ∅, l, 0, by simp, by simp, p, Link.empty o⟩

theorem Arm.add (p : Arm o a A l) (q : Link o B r) : Arm o a (A ∪ B) (l+r) := by
  obtain ⟨ha,P,Q,x,y,rfl,rfl,h,k⟩ := p
  exact ⟨ha,P,Q ∪ B,x,y+r,by rw [union_assoc],by ring,h,k.add q⟩

theorem Branch.expose (t : Branch o A l) (ho : o ∉ A) : ∃ a, Arm o a A l := by
  induction t with
  | tip a b =>
    have h : a ≠ b := by simpa using ho
    exact ⟨b,by simpa using Arm.make h (Link.self b)⟩
  | fork a b t s _ ih _ =>
    by_cases h : a = b
    · subst a
      obtain ⟨x,hx⟩ := ih (fun h => ho (mem_union_left _ h))
      exact ⟨x,by simpa using hx.add s.link⟩
    · exact ⟨b,by rw [add_assoc]; exact Arm.make h (t.link.add s.link)⟩

theorem Full.arm (t : Full o a A l) : Arm o a A l := by
  cases t with
  | tip h => simpa using Arm.make h (Link.self _)
  | fork h tl tr _ _ => rw [add_assoc]; exact Arm.make h (tl.branch.link.add tr.branch.link)

theorem Arm.angle (p : Arm o a A l) (q : Arm o b B m) (k : Link o C n)
    (h : l + m + n ≤ steiner (A ∪ B ∪ C)) : ‖ray o a + ray o b‖ ≤ 1 := by
  apply open_angle p.1 q.1
  intro x
  obtain ⟨_,U,V,u,v,rfl,rfl,f,g⟩ := p
  obtain ⟨_,W,Z,w,z,rfl,rfl,i,j⟩ := q
  have H := ((((f.extend x).add (i.extend x)).extend o).add (g.add j) |>.add k).lower
  rw [show U ∪ V ∪ (W ∪ Z) ∪ C = U ∪ W ∪ (V ∪ Z) ∪ C by ac_rfl] at h
  linarith

theorem Arm.balance (p : Arm o a A l) (q : Arm o b B m) (k : Arm o c C n)
    (h : l + m + n ≤ steiner (A ∪ B ∪ C)) :
    ray o a + ray o b + ray o c = 0 := by
  refine three_balance (ray_norm p.1) (ray_norm q.1) (ray_norm k.1)
    (p.angle q k.link h) (p.angle k q.link ?_) (q.angle k p.link ?_)
  all_goals convert h using 1 <;> ac_rfl

theorem Arm.no_four (p : Arm o a A l) (q : Arm o b B m) (k : Arm o c C n)
    (s : Arm o d D r) (h : l + m + n + r ≤ steiner (A ∪ B ∪ C ∪ D)) : False := by
  refine four_impossible (ray_norm p.1) (ray_norm q.1) (ray_norm k.1) (ray_norm s.1)
    (p.angle q (k.link.add s.link) ?_) (p.angle k (q.link.add s.link) ?_)
    (p.angle s (q.link.add k.link) ?_) (q.angle k (p.link.add s.link) ?_)
    (q.angle s (p.link.add k.link) ?_) (k.angle s (p.link.add q.link) ?_)
  all_goals convert h using 1 <;> ac_rfl

end GilbertPollak.Plane
end
end

/-! ## Attainment -/
section
/-!
Existence of a minimizing branch in the Euclidean plane.

Moving an anchor increases the infimum by at most the distance moved.
Thus each split has a continuous cost as a function of its first junction.
The cost dominates the distance to the anchor, so a compact ball suffices
to find the minimum. The finite choice of a split and induction on strict
subsets then give an actual branch attaining the infimum.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- Add the segment from the new anchor to the old one. -/
theorem steiner_insert_le (a b : ℂ) (P : Finset ℂ) :
    steiner (insert a P) ≤ dist a b + steiner (insert b P) := by
  suffices steiner (insert a P) - dist a b ≤ steiner (insert b P) by linarith
  apply le_csInf (costs_nonempty _)
  rintro _ ⟨F, hj, rfl⟩
  have hg : Joins (insert a P) ({(a,b)} ∪ F) := by
    apply joins_at.mpr
    intro c hc x hx
    have hab : c a = c b := hc (a,b) (mem_union_left _ (mem_singleton_self _))
    exact (joins_at.mp hj c (fun e he => hc e (mem_union_right _ he)) x hx).trans hab.symm
  have h := (steiner_le hg).trans (len_union _ _)
  rw [show len {(a,b)} = dist a b by simp [len]] at h
  linarith

theorem lipschitz_steiner_insert (P : Finset ℂ) :
    LipschitzWith 1 (fun a : ℂ => steiner (insert a P)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := steiner_insert_le b a P
  rw [dist_comm b a] at h
  exact abs_le.mpr ⟨by linarith, by linarith [steiner_insert_le a b P]⟩

private abbrev Parts := Finset ℂ × Finset ℂ

private def splits (P : Finset ℂ) : Finset Parts :=
  (P.powerset ×ˢ P.powerset).filter fun D =>
    D.1.Nonempty ∧ D.2.Nonempty ∧ Disjoint D.1 D.2 ∧ D.1 ∪ D.2 = P

private def forkCost (a : ℂ) (D : Parts) (x : ℂ) : ℝ :=
  dist a x + steiner (insert x D.1) + steiner (insert x D.2)

private theorem fork_min (a : ℂ) (D : Parts) :
    ∃ x, ∀ y, forkCost a D x ≤ forkCost a D y := by
  let f := forkCost a D
  have hf : Continuous f :=
    ((continuous_const.dist continuous_id).add (lipschitz_steiner_insert D.1).continuous).add
      (lipschitz_steiner_insert D.2).continuous
  have bound (y : ℂ) : dist a y ≤ f y :=
    (le_add_of_nonneg_right (steiner_nonneg _)).trans (le_add_of_nonneg_right (steiner_nonneg _))
  have ha : a ∈ Metric.closedBall a (f a) := Metric.mem_closedBall'.mpr (bound a)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall a (f a)).exists_isMinOn ⟨a, ha⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : dist a y ≤ f a
  · exact hx (Metric.mem_closedBall'.mpr hy)
  · exact (hx ha).trans ((le_of_not_ge hy).trans (bound y))

private theorem classify {a : ℂ} {P : Finset ℂ} {l : ℝ} (t : Branch a P l) :
    (∃ x, P = {x} ∧ l = dist a x) ∨ ∃ D ∈ splits P, ∃ x, forkCost a D x ≤ l := by
  cases t with
  | tip a b => exact Or.inl ⟨b, rfl, rfl⟩
  | @fork U V l r a b tl tr hd =>
    right
    refine ⟨(U,V), mem_filter.mpr ⟨?_, tl.nonempty, tr.nonempty, hd, rfl⟩, b, ?_⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,
        mem_powerset.mpr subset_union_right⟩
    · exact add_le_add (add_le_add le_rfl tl.ge_steiner) tr.ge_steiner

private theorem of_min {a : ℂ} {P : Finset ℂ} {l : ℝ} (t : Branch a P l)
    (h : ∀ r, Branch a P r → l ≤ r) : Branch a P (steiner (insert a P)) := by
  rw [le_antisymm t.ge_steiner ((branch_bound t.nonempty l).mpr h)]
  exact t

/-- A minimum exists also when the anchor is itself one of the leaves.
Zero-length segments are allowed by the branch constructors. -/
theorem attained_branch (a : ℂ) (P : Finset ℂ) (hp : P.Nonempty) :
    Branch a P (steiner (insert a P)) := by
  induction P using Finset.strongInductionOn generalizing a with
  | _ P ih =>
    by_cases hs : (splits P).Nonempty
    case neg =>
      obtain ⟨l, t, _⟩ := branch_of_graph (complete_joins (insert a P)) hp
      have tip {r : ℝ} (u : Branch a P r) : ∃ b, P = {b} ∧ r = dist a b := by
        rcases classify u with h | ⟨D, hd, _⟩
        · exact h
        · exact (hs ⟨D, hd⟩).elim
      apply of_min t
      intro r u
      obtain ⟨b, hb, hl⟩ := tip t
      obtain ⟨c, hc, hr⟩ := tip u
      rw [hl, hr, singleton_inj.mp (hb.symm.trans hc)]
    let root (D : Parts) := Classical.choose (fork_min a D)
    have root_min (D : Parts) (x : ℂ) : forkCost a D (root D) ≤ forkCost a D x :=
      Classical.choose_spec (fork_min a D) x
    obtain ⟨D, hD, hbest⟩ := exists_min_image (splits P) (fun E => forkCost a E (root E)) hs
    obtain ⟨hu, hv, hd, he⟩ := (mem_filter.mp hD).2
    have lu : D.1 ⊂ P := by
      rw [← he]
      refine ⟨subset_union_left, fun h => ?_⟩
      obtain ⟨x, hx⟩ := hv
      exact disjoint_left.mp hd (h (mem_union_right _ hx)) hx
    have lv : D.2 ⊂ P := by
      rw [← he]
      refine ⟨subset_union_right, fun h => ?_⟩
      obtain ⟨x, hx⟩ := hu
      exact disjoint_left.mp hd hx (h (mem_union_left _ hx))
    have t : Branch a P (forkCost a D (root D)) := by
      rw [← he]
      exact .fork a (root D) (ih _ lu _ hu) (ih _ lv _ hv) hd
    apply of_min t
    intro r u
    rcases classify u with ⟨b, hb, _⟩ | ⟨E, hE, x, hx⟩
    · have h₁ := card_pos.mpr hu
      have h₂ := card_lt_card lu
      rw [hb, card_singleton] at h₂
      omega
    · exact (hbest E hE).trans ((root_min E x).trans hx)

/-- The infimum over all finite connected segment networks is a minimum. -/
theorem steiner_attained (P : Finset ℂ) :
    ∃ F : Graph, Joins P F ∧ len F = steiner P := by
  by_cases hp : P.Nonempty
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨F, hj, hl⟩ := (attained_branch a P ⟨a, ha⟩).graph
    rw [insert_eq_of_mem ha] at hj hl
    exact ⟨F, hj, le_antisymm hl (steiner_le hj)⟩
  · rw [not_nonempty_iff_eq_empty.mp hp]
    have h : Joins ∅ ∅ := by intro c hc x hx; simp at hx
    exact ⟨∅, h, le_antisymm (by simpa [len] using steiner_nonneg ∅) (steiner_le h)⟩

end GilbertPollak.Plane
end
end

/-! ## Reduction -/
section
/-!
Reduction to full equilibrated trees. Terminal splits are handled by
strong induction on the terminal set. At a junction all three components
are retained, so a zero edge between two junctions would expose four
unit directions with pairwise angle at least 120 degrees.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b c o : ℂ} {A B C T : Finset ℂ} {l m n : ℝ}

def Indecomposable (T : Finset ℂ) : Prop :=
  ∀ (U V : Finset ℂ) (z : ℂ), U ⊂ T → V ⊂ T → U ∪ V = T →
    z ∈ U → z ∈ V → steiner T < steiner U + steiner V

private theorem unsplit_aux (h : Indecomposable T) (u : A ∪ B ∪ C = T)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (b0 : B.Nonempty) (c0 : C.Nonempty)
    (p : Link o A l) (q : Link o B m) (r : Link o C n)
    (cost : l + m + n ≤ steiner T) (ho : o ∈ A) : False := by
  obtain ⟨x,hx⟩ := b0
  obtain ⟨y,hy⟩ := c0
  subst T
  have G : A ∪ C ⊂ A ∪ B ∪ C := by
    refine ⟨?_,fun H => ?_⟩
    · intro w hw
      simp only [mem_union] at *
      tauto
    · have h' := mem_union.mp (H (mem_union_left C (mem_union_right A hx)))
      exact h'.elim (fun ha => disjoint_left.mp ab ha hx) (disjoint_left.mp bc hx)
  have K : insert o B ⊂ A ∪ B ∪ C := by
    refine ⟨?_,fun H => ?_⟩
    · intro w hw
      simp only [mem_union,mem_insert] at *
      rcases hw with rfl|hw
      · exact Or.inl (Or.inl ho)
      · exact Or.inl (Or.inr hw)
    · have hy' := mem_insert.mp (H (mem_union_right (A ∪ B) hy))
      rcases hy' with h' | h'
      · subst y
        exact disjoint_left.mp ac ho hy
      · exact disjoint_left.mp bc h' hy
  have eq : A ∪ C ∪ insert o B = A ∪ B ∪ C := by
    ext w
    simp only [mem_union,mem_insert]
    by_cases hw : w = o
    · simp [hw,ho]
    · tauto
  have bad := h _ _ o G K eq (mem_union_left _ ho) (mem_insert_self _ _)
  linarith [(p.add r).lower,q.ins]

private theorem unsplit (h : Indecomposable T) (u : A ∪ B ∪ C = T)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (a0 : A.Nonempty) (b0 : B.Nonempty) (c0 : C.Nonempty)
    (p : Link o A l) (q : Link o B m) (r : Link o C n)
    (cost : l + m + n ≤ steiner T) : o ∉ T := by
  intro hmem
  rw [← u,mem_union,mem_union] at hmem
  rcases hmem with (ha|hb)|hc
  · exact unsplit_aux h u ab ac bc b0 c0 p q r cost ha
  · exact unsplit_aux h (by rw [← u]; ac_rfl) ab.symm bc ac a0 c0 q p r (by linarith) hb
  · exact unsplit_aux h (by rw [← u]; ac_rfl) ac.symm bc.symm ab a0 b0 r p q (by linarith) hc

/-- A complement at the root terminal, or two accessible outside arms
at a previously visited junction. -/
private def Outside (T : Finset ℂ) (o : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  o ∈ T ∨ ∃ B C m n b c, A = B ∪ C ∧ l = m+n ∧ Arm o b B m ∧ Arm o c C n

private theorem to_full (prime : Indecomposable T) (t : Branch a A l)
    (u : A ∪ C = T) (apart : Disjoint A C) (c0 : C.Nonempty)
    (avoid : a ∉ A) (rest : Link a C n) (out : Outside T a C n)
    (cost : l + n ≤ steiner T) : ∃ b, Full a b A l := by
  induction t generalizing C n with
  | tip a b => exact ⟨b, .tip (by simpa using avoid)⟩
  | @fork A B l m a b t s ab il ir =>
    obtain ⟨ac,bc⟩ := disjoint_union_left.mp apart
    have H : l + m + (dist b a + n) ≤ steiner T := by rw [dist_comm]; linarith
    have hn := unsplit prime u ab ac bc t.nonempty s.nonempty c0
      t.link s.link (rest.extend b) H
    have na : b ∉ A := fun he => hn (u ▸ mem_union_left _ (mem_union_left _ he))
    have nb : b ∉ B := fun he => hn (u ▸ mem_union_left _ (mem_union_right _ he))
    obtain ⟨x,hx⟩ := t.expose na
    obtain ⟨y,hy⟩ := s.expose nb
    have hne : a ≠ b := by
      intro he
      subst a
      rcases out with he | ⟨D,E,v,w,d,e,rfl,rfl,hd,he⟩
      · exact hn he
      · apply hx.no_four hy hd he
        rw [show A ∪ B ∪ D ∪ E = T by rw [union_assoc (A ∪ B) D E]; exact u]
        rw [dist_self] at cost
        linarith
    have h0 := Arm.make hne.symm rest
    have restL := hy.link.add h0.link
    have restR := hx.link.add h0.link
    obtain ⟨c,hc⟩ := il (C := B ∪ C) (n := m + (dist b a + n)) (by rw [← union_assoc]; exact u)
      (disjoint_union_right.mpr ⟨ab,ac⟩) (c0.mono subset_union_right)
      na restL (.inr ⟨_,_,_,_,_,_,rfl,rfl,hy,h0⟩) (by linarith)
    obtain ⟨d,hd⟩ := ir (C := A ∪ C) (n := l + (dist b a + n)) (by rw [← u]; ac_rfl)
      (disjoint_union_right.mpr ⟨ab.symm,bc⟩) (c0.mono subset_union_right)
      nb restR (.inr ⟨_,_,_,_,_,_,rfl,rfl,hx,h0⟩) (by linarith)
    refine ⟨_,.fork hne hc hd ab ?_⟩
    exact h0.balance hc.arm hd.arm (by rw [show C ∪ A ∪ B = T by rw [← u]; ac_rfl]; linarith)

/-- In an indecomposable terminal set one can choose any terminal as the
root. Every positive-length segment and every junction balance is explicit. -/
theorem full_minimum (prime : Indecomposable T) (ha : a ∈ T) (ht : 1 < T.card) :
    ∃ b, Full a b (T.erase a) (steiner T) := by
  have hp : (T.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have t := attained_branch a (T.erase a) hp
  rw [insert_erase ha] at t
  exact to_full prime t (C := {a}) (n := 0)
    (by rw [union_comm, singleton_union, insert_erase ha])
    (by simp) (singleton_nonempty _) (notMem_erase _ _) (Link.self a)
    (.inl ha) (by simp)

/-- Complete reduction to indecomposable positive full minimizers. -/
theorem full_reduction (bound : ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T →
    a ∈ T → 1 < T.card → Full a b (T.erase a) (steiner T) →
    rho * mst T ≤ steiner T) : Conjecture := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases small : T.card ≤ 1
    · rw [small_mst small, mul_zero]
      exact steiner_nonneg _
    by_cases prime : Indecomposable T
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨b,hb⟩ := full_minimum prime ha (by omega)
      exact bound T a b prime ha (by omega) hb
    · unfold Indecomposable at prime
      push Not at prime
      obtain ⟨U,V,z,hu,hv,he,hzu,hzv,h⟩ := prime
      have m := mst_union hzu hzv
      rw [he] at m
      have s := mul_le_mul_of_nonneg_left m rho_pos.le
      linarith [ih U hu,ih V hv]

end GilbertPollak.Plane
end
end
