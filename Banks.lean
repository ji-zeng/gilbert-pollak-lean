import Axes

/-!
Initial height on a capped layout.

The constants of the affine pieces are cumulative moments of the leaf
forces. A subtree moment reduces to the moment on its initial edge.
Consequently two incident pieces agree at the edge, with the larger
piece on its own side near an interior contact.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows Filter
open scoped Classical Topology

variable {u a b c d : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P : Finset ℂ} {l : ℝ}

/-- Sum of moments up to and including leaf j. Slot zero is the root. -/
def bankMoment (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) (j : ℕ) : ℝ :=
  ∑ k ∈ range j, wedge (vec u (X k) (Y k) - vec u (X (k+1)) (Y (k+1))) (p (k+1))

private theorem ray_moment (h : a ≠ b) : wedge (ray a b) b = wedge (ray a b) a := by
  have hn : (↑(dist a b) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  have he : (↑(dist a b) : ℂ) * ray a b = b - a := mul_div_cancel₀ _ hn
  apply sub_eq_zero.mp
  calc
    _ = wedge (ray a b) (b-a) := by
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    _ = 0 := by
      rw [← he]
      simp only [wedge, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

/-- Summing over the head side of the edge a→b leaves a single force
acting on its line. This includes the edge incident to the root. -/
theorem Layout.moment (T : Layout u p X Y i j E a b P l) :
    bankMoment u p X Y j - bankMoment u p X Y i =
      wedge (vec u (X i) (Y i) - vec u (X j) (Y j)) a := by
  induction T with
  | tip h leaf he =>
    unfold bankMoment
    rw [sum_range_succ, add_sub_cancel_left, leaf, he, ray_moment h]
  | @fork i k j E F a b c d P Q l r h he L R hd hb pos hl hr =>
    have add : wedge (vec u (X i) (Y i) - vec u (X k) (Y k)) b +
               wedge (vec u (X k) (Y k) - vec u (X j) (Y j)) b =
               wedge (vec u (X i) (Y i) - vec u (X j) (Y j)) b := by
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    rw [he, ray_moment h] at add
    rw [he]
    linarith only [hl, hr, add]

/-- Every reciprocal edge is the base of a subtree interval. -/
theorem Layout.subtree (T : Layout u p X Y i j E a b P l) :
    ∀ s t, E s t → ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout u p X Y s t F c d Q r := by
  induction T with
  | tip h leaf he =>
    rintro s t ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, _, .tip h leaf he⟩
  | fork h he L R hd hb pos hl hr =>
    intro s t e
    rcases e with e | e | ⟨rfl, rfl⟩
    · exact hl s t e
    · exact hr s t e
    · exact ⟨_, _, _, _, _, .fork h he L R hd hb pos⟩

namespace Reciprocal
variable (R : Reciprocal a b P l)

/-- The first piece has constant term zero. The normalization by rho
is the same as for the linear parts in form. -/
def panel (i : ℕ) (z : ℂ) : ℝ :=
  form R.u (R.X i) (R.Y i) z + (-bankMoment R.u R.p R.X R.Y i / rho)

theorem panel_continuous (i : ℕ) : Continuous (R.panel i) := by
  unfold panel form wedge
  exact (((((continuous_const.mul Complex.continuous_im).sub
    (continuous_const.mul Complex.continuous_re)).neg).div_const rho).add continuous_const)

theorem panel_midpoint (i : ℕ) {x y z : ℂ} (h : y + z = 2*x) :
    2 * R.panel i x = R.panel i y + R.panel i z := by
  rw [two_mul] at h
  have h' := congrArg (form R.u (R.X i) (R.Y i)) h
  rw [form_add, form_add] at h'
  unfold panel
  linarith only [h']

/-- Along the oriented edge c→d, gap i is on the right and j on the left.
This formula fixes both the sign and the constant of the jump. -/
theorem panel_jump {F : Edges} {Q : Finset ℂ} {r : ℝ}
    (T : Layout R.u R.p R.X R.Y i j F c d Q r) (z : ℂ) :
    R.panel j z - R.panel i z = wedge (ray c d) (z-c) / rho := by
  have hm := T.moment
  have h : bankMoment R.u R.p R.X R.Y j =
      wedge (vec R.u (R.X i) (R.Y i) - vec R.u (R.X j) (R.Y j)) c +
      bankMoment R.u R.p R.X R.Y i := sub_eq_iff_eq_add.mp hm
  unfold panel form
  rw [h, ← T.base]
  simp only [wedge, Complex.sub_re, Complex.sub_im]
  ring

end Reciprocal

variable {D : Type*} [MetricSpace D]

/-- Geometric input for the initial height. Distinct gaps in contact meet
on the initial segment of the corresponding subtree. At interior points
of contact its two banks locally occupy the specified half-planes.
No half-plane condition is imposed at a boundary leaf, where the sector
can wrap. All incidence and neighborhood statements are intrinsic. -/
structure Banks (R : Reciprocal a b P l) (A : Atlas D) where
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i, IsClosed {x | gap i x}
  cover : ∀ x, ∃ i, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ A.dev x = c + t • ray c d) ∧
      (A.inside x → ∃ δ > 0, ∀ y, dist y x < δ →
        (gap i y → wedge (ray c d) (A.dev y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (A.dev y - c)))

namespace Banks
variable {R : Reciprocal a b P l} {A : Atlas D} (B : Banks R A)

private theorem agree {x : D} (e : R.E i j) (hi : B.gap i x) (hj : B.gap j x) :
    R.panel i (A.dev x) = R.panel j (A.dev x) := by
  obtain ⟨c, d, F, Q, r, T, ⟨t, _, _, ht⟩, _⟩ := B.contact i j x e hi hj
  symm
  apply sub_eq_zero.mp
  rw [R.panel_jump T, ht, add_sub_cancel_left]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Read any incident piece. The value is independent of the choice. -/
def old (x : D) : ℝ := R.panel (Classical.choose (B.cover x)) (A.dev x)

theorem old_eq (i : ℕ) (x : D) (hi : B.gap i x) : B.old x = R.panel i (A.dev x) := by
  let j := Classical.choose (B.cover x)
  have hj : B.gap j x := Classical.choose_spec (B.cover x)
  change R.panel j (A.dev x) = R.panel i (A.dev x)
  rcases B.meet j i x hj hi with h | h | h
  · rw [h]
  · exact B.agree h hj hi
  · exact (B.agree h hi hj).symm

theorem old_affine : ∀ i, ∃ b : ℝ, ∀ x, B.gap i x →
    B.old x = form R.u (R.X i) (R.Y i) (A.dev x) + b :=
  fun i => ⟨-bankMoment R.u R.p R.X R.Y i / rho, B.old_eq i⟩

/-- For a finite closed cover, a local assertion on every incident gap
holds in a neighborhood. The other gaps can be avoided simultaneously. -/
private theorem nearby (x : D) {q : D → Prop}
    (h : ∀ i, B.gap i x → ∀ᶠ y in 𝓝 x, B.gap i y → q y) : ∀ᶠ y in 𝓝 x, q y := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ range (R.n + 1), B.gap i y → q y := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : B.gap i x
    · exact h i hi
    · have hnot : ∀ᶠ y in 𝓝 x, ¬ B.gap i y :=
        (B.closed i).isOpen_compl.mem_nhds hi
      exact hnot.mono fun y hy hg => (hy hg).elim
  refine hall.mono ?_
  intro y hy
  obtain ⟨i, hi⟩ := B.cover y
  exact hy i (mem_range.mpr (Nat.lt_succ_of_le (B.finite i y hi))) hi

theorem old_continuous : Continuous B.old := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rw [← Metric.eventually_nhds_iff]
  apply B.nearby
  intro i hi
  have hc : ContinuousAt (fun y => R.panel i (A.dev y)) x :=
    ((R.panel_continuous i).comp A.continuous).continuousAt
  have he : ∀ᶠ y in 𝓝 x, dist (R.panel i (A.dev y)) (R.panel i (A.dev x)) < ε :=
    Metric.eventually_nhds_iff.mpr (Metric.continuousAt_iff.mp hc ε hε)
  refine he.mono ?_
  intro y hy hg
  rw [B.old_eq i x hi, B.old_eq i y hg]
  exact hy

/-- Every incident affine piece supports the height locally at an
interior point. At a junction the argument compares gaps pairwise. -/
theorem old_support (i : ℕ) (x : D) (hx : A.inside x) (hi : B.gap i x) :
    ∀ᶠ y in 𝓝 x, R.panel i (A.dev y) ≤ B.old y := by
  apply B.nearby
  intro j hj
  rcases B.meet i j x hi hj with h | h | h
  · subst j
    exact Eventually.of_forall fun y hy => (B.old_eq i y hy).symm.le
  · obtain ⟨c, d, F, Q, r, T, _, hs⟩ := B.contact i j x h hi hj
    obtain ⟨δ, hδ, ht⟩ := hs hx
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro y hy hg
    rw [B.old_eq j y hg, ← sub_nonneg, R.panel_jump T]
    exact div_nonneg ((ht y hy).2 hg) rho_pos.le
  · obtain ⟨c, d, F, Q, r, T, _, hs⟩ := B.contact j i x h hj hi
    obtain ⟨δ, hδ, ht⟩ := hs hx
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro y hy hg
    rw [B.old_eq j y hg, ← sub_nonpos, R.panel_jump T]
    exact div_nonpos_of_nonpos_of_nonneg ((ht y hy).1 hg) rho_pos.le

theorem old_convex : A.ConvexHeight B.old := by
  refine ⟨B.old_continuous, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := B.cover x
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp (B.old_support i x hx hi)
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hm
  rw [B.old_eq i x hi, R.panel_midpoint i hm]
  exact add_le_add (hs hy) (hs hz)

end Banks
end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Layout.moment
#print axioms GilbertPollak.Plane.Layout.subtree
#print axioms GilbertPollak.Plane.Reciprocal.panel_jump
#print axioms GilbertPollak.Plane.Banks.old_affine
#print axioms GilbertPollak.Plane.Banks.old_convex
