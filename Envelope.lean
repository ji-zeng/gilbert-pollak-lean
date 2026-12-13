import Atlas
import PhysicalLines
import Mathlib.Analysis.Normed.Module.Normalize

/-!
The greatest continuous locally convex height on a compact flat disk,
with fixed boundary data admitting one continuous locally convex extension.

The maximum principle uses the rightmost maximizer in developed coordinates.
All local competitors share the same short straight segments in a chart.
This gives a common midpoint radius and, together with radial segments at
the boundary, a common upper estimate for the pointwise supremum.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
open scoped Topology

variable {D : Type*} [MetricSpace D] {A : Atlas D}

/-- Local midpoint inequalities suffice on any continuous lift of a
straight parametrized segment, even when its endpoints are on the boundary. -/
theorem ConvexHeight.straight_secant {u : D → ℝ} (hu : A.ConvexHeight u)
    {p : ℝ → D} {a b : ℝ} {w v : ℂ}
    (hc : ContinuousOn p (Icc a b))
    (hi : ∀ t ∈ Ioo a b, A.inside (p t))
    (hs : ∀ t ∈ Icc a b, A.dev (p t) = w + t • v) :
    Rows.ChordConvex (u ∘ p) a b := by
  apply Rows.ChordConvex.of_local_midpoints (hu.1.comp_continuousOn hc)
  intro t hl hr
  obtain ⟨d, hd, hm⟩ := hu.2 _ (hi _ ⟨hl, hr⟩)
  have ht : t ∈ Icc a b := ⟨hl.le, hr.le⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousOn_iff.mp hc t ht d hd
  refine ⟨δ, hδ, ?_⟩
  intro e he heδ h₁ h₂
  have hm₁ : t-e ∈ Icc a b := ⟨h₁, by linarith⟩
  have hm₂ : t+e ∈ Icc a b := ⟨by linarith, h₂⟩
  have hleft := hnear _ hm₁ (by
    rw [Real.dist_eq, show t-e-t = -e by ring, abs_neg, abs_of_pos he]
    exact heδ)
  have hright := hnear _ hm₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]
    exact heδ)
  apply hm _ _ hleft hright
  rw [hs _ hm₁, hs _ hm₂, hs _ ht, add_add_add_comm, ← add_smul,
    show t-e+(t+e) = t+t by ring, add_smul, two_mul, add_add_add_comm]

/-- An interior maximum forces equality at both ends of each sufficiently
short diameter. This excludes an interior rightmost maximizer. -/
theorem ConvexHeight.boundary_bound [CompactSpace D] {u : D → ℝ} (hu : A.ConvexHeight u)
    {M : ℝ} (hb : ∀ x, ¬ A.inside x → u x ≤ M) (x : D) : u x ≤ M := by
  obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ hu.1.continuousOn
  have top (y : D) : u y ≤ u z := hmax (mem_univ _)
  let S := {y | u y = u z}
  have hs : IsCompact S := (isClosed_eq hu.1 continuous_const).isCompact
  obtain ⟨o, ho, hright⟩ := hs.exists_isMaxOn ⟨z, rfl⟩
    (Complex.continuous_re.comp A.continuous).continuousOn
  change u o = u z at ho
  by_cases hin : A.inside o
  · obtain ⟨d, hd, hmid⟩ := hu.2 o hin
    obtain ⟨r, hr, _, hiso, honto⟩ := A.chart o hin
    obtain ⟨s, hs₀, hsd⟩ := exists_between (lt_min hd hr)
    obtain ⟨hsd, hsr⟩ := lt_min_iff.mp hsd
    have hplus : dist (A.dev o + (s : ℂ)) (A.dev o) = s := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    have hminus : dist (A.dev o - (s : ℂ)) (A.dev o) = s := by
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hs₀.le]
    obtain ⟨y, hy, hey⟩ := honto _ (mem_ball.mpr (hplus.trans_lt hsr))
    obtain ⟨w, hw, hew⟩ := honto _ (mem_ball.mpr (hminus.trans_lt hsr))
    have hy' : dist y o < d := by
      rw [← hiso y hy o (mem_ball_self hr), hey, hplus]
      exact hsd
    have hw' : dist w o < d := by
      rw [← hiso w hw o (mem_ball_self hr), hew, hminus]
      exact hsd
    have hh := hmid y w hy' hw' (by rw [hey, hew]; ring)
    have hyS : y ∈ S := show u y = u z by linarith [top y, top w]
    have hle : (A.dev y).re ≤ (A.dev o).re := hright hyS
    rw [hey, Complex.add_re, Complex.ofReal_re] at hle
    linarith
  · exact (top x).trans (ho.symm.le.trans (hb o hin))

variable (A)

/-- A single chart and radius give a continuous short segment through
the center and any nearby point. The opposite point is uniquely determined
within this chart, independent of all choices of lifts on other sheets. -/
private theorem short_segments (x : D) (hx : A.inside x) :
    ∃ r > 0, ∀ y, dist y x < r → ∃ (p : ℝ → D) (v : ℂ),
      p 0 = x ∧ p (dist y x) = y ∧
      ContinuousOn p (Icc (-r) r) ∧ (∀ t ∈ Icc (-r) r, A.inside (p t)) ∧
      (∀ t ∈ Icc (-r) r, A.dev (p t) = A.dev x + t • v) ∧
      ∀ z, dist z x < r → A.dev y + A.dev z = 2 * A.dev x → p (-dist y x) = z := by
  obtain ⟨R, hR, hinside, hiso, honto⟩ := A.chart x hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  refine ⟨r, hr, ?_⟩
  intro y hy
  have hxB : x ∈ ball x R := mem_ball_self hR
  have hyB : y ∈ ball x R := mem_ball.mpr (hy.trans hrR)
  let v := NormedSpace.normalize (A.dev y - A.dev x)
  have hv : ‖v‖ ≤ 1 := by
    by_cases h : A.dev y - A.dev x = 0
    · simp [v, h]
    · exact (NormedSpace.norm_normalize h).le
  have he : dist y x • v = A.dev y - A.dev x := by
    rw [← hiso y hyB x hxB, dist_eq_norm]
    exact NormedSpace.norm_smul_normalize _
  have lift (t : ℝ) : ∃ z, t ∈ Icc (-r) r →
      z ∈ ball x R ∧ A.dev z = A.dev x + t • v := by
    by_cases ht : t ∈ Icc (-r) r
    · have hdev : A.dev x + t • v ∈ ball (A.dev x) R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans_lt
          ((abs_le.mpr ht).trans_lt hrR)
      obtain ⟨z, hz⟩ := honto _ hdev
      exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h => (ht h).elim⟩
  let p (t : ℝ) := (lift t).choose
  have h (t : ℝ) (ht : t ∈ Icc (-r) r) :
      p t ∈ ball x R ∧ A.dev (p t) = A.dev x + t • v := (lift t).choose_spec ht
  have unique (t : ℝ) (ht : t ∈ Icc (-r) r) (z : D) (hz : z ∈ ball x R)
      (heq : A.dev x + t • v = A.dev z) : p t = z := by
    apply dist_eq_zero.mp
    rw [← hiso _ (h t ht).1 z hz, (h t ht).2, heq, dist_self]
  have hd : 0 ≤ dist y x := dist_nonneg
  refine ⟨p, v, unique 0 ⟨by linarith, hr.le⟩ x hxB (by simp),
    unique _ ⟨by linarith, hy.le⟩ y hyB (by rw [he, add_sub_cancel]),
    ?_, fun t ht => hinside _ (h t ht).1, fun t ht => (h t ht).2, ?_⟩
  · apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro s hs hst
    rw [← hiso _ (h s hs).1 _ (h t ht).1, (h s hs).2, (h t ht).2,
      dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [Real.dist_eq] at hst
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans_lt hst
  · intro z hz hsum
    apply unique _ ⟨by linarith, by linarith⟩ z (mem_ball.mpr (hz.trans hrR))
    rw [neg_smul, he, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← two_mul, ← hsum,
      add_sub_cancel_left]

/-- The radius in the midpoint inequality may be chosen independently
of the locally convex function. -/
theorem uniform_midpoint (x : D) (hx : A.inside x) :
    ∃ d > 0, ∀ u, A.ConvexHeight u → ∀ y z, dist y x < d → dist z x < d →
      A.dev y + A.dev z = 2 * A.dev x → 2 * u x ≤ u y + u z := by
  obtain ⟨r, hr, h⟩ := A.short_segments x hx
  refine ⟨r, hr, ?_⟩
  intro u hu y z hy hz hsum
  obtain ⟨p, v, h₀, h₁, hc, hi, hs, hopp⟩ := h y hy
  have hz' := hopp z hz hsum
  rcases dist_nonneg (x := y) (y := x) |>.eq_or_lt with he | hd
  · rw [← h₁, ← hz', ← he, neg_zero, h₀, two_mul]
  have hcv := hu.straight_secant hc (fun t ht => hi t ⟨ht.1.le, ht.2.le⟩) hs
  have hle := hcv (-dist y x) 0 (dist y x) (by linarith) (neg_lt_zero.mpr hd) hd hy.le
  simp only [Function.comp_apply, h₀, h₁, hz'] at hle
  apply le_of_mul_le_mul_right _ hd
  linarith

/-- Both a chart center and a boundary sector have the radial extension
property. Only the latter needs a separate hypothesis. -/
private theorem all_radial (hr : A.Radial) (x : D) :
    ∃ r > 0, ∀ y, A.inside y → dist y x < r → ∃ (p : ℝ → D) (v : ℂ),
      p 0 = x ∧ p (dist y x) = y ∧
      ContinuousOn p (Icc 0 r) ∧ (∀ t ∈ Ioo 0 r, A.inside (p t)) ∧
      (∀ t ∈ Icc 0 r, A.dev (p t) = A.dev x + t • v) := by
  by_cases hx : A.inside x
  · obtain ⟨r, hr', h⟩ := A.short_segments x hx
    have sub : Icc 0 r ⊆ Icc (-r) r := fun _ ht => ⟨(neg_nonpos.mpr hr'.le).trans ht.1, ht.2⟩
    refine ⟨r, hr', ?_⟩
    intro y _ hy
    obtain ⟨p, v, h₀, h₁, hc, hi, hs, _⟩ := h y hy
    exact ⟨p, v, h₀, h₁, hc.mono sub, fun t ht => hi t (sub ⟨ht.1.le, ht.2.le⟩),
      fun t ht => hs t (sub ht)⟩
  · exact hr x hx

/-- A cone with apex value b at x bounds all competitors whose value
at x is at most b and whose global upper bound is M. -/
private theorem radial_estimate (hr : A.Radial) (x : D) :
    ∃ r > 0, ∀ y, A.inside y → dist y x < r → ∀ u, A.ConvexHeight u →
      ∀ b M : ℝ, u x ≤ b → (∀ z, u z ≤ M) →
        u y ≤ (M-b) * dist y x / r + b := by
  obtain ⟨r, hr', h⟩ := A.all_radial hr x
  refine ⟨r, hr', ?_⟩
  intro y hi hy u hu b M hb hM
  rcases eq_or_ne y x with rfl | hne
  · simpa using hb
  obtain ⟨p, v, h₀, h₁, hc, hi', hs⟩ := h y hi hy
  have hsec := hu.straight_secant hc hi' hs 0 (dist y x) r le_rfl (dist_pos.mpr hne) hy le_rfl
  simp only [Function.comp_apply, h₀, h₁] at hsec
  rw [← sub_le_iff_le_add, le_div_iff₀ hr']
  have hleft := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hy.le)
  have hright := mul_le_mul_of_nonneg_right (hM (p r)) (dist_nonneg (x := y) (y := x))
  linarith

/-- The pointwise supremum of all locally convex continuous extensions
is itself a locally convex continuous extension. No choice or continuity
of a global line family is needed. -/
theorem greatest_exists [CompactSpace D] (A : Atlas D) (hr : A.Radial)
    {g : D → ℝ} (hg : A.ConvexHeight g) : ∃ u, A.Greatest g u := by
  let S (x : D) := {t : ℝ | ∃ f : D → ℝ, A.ConvexHeight f ∧
    (∀ y, ¬ A.inside y → f y = g y) ∧ f x = t}
  have ne (x : D) : (S x).Nonempty := ⟨g x, g, hg, fun _ _ => rfl, rfl⟩
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hg.1.continuousOn
  have bound (f : D → ℝ) (hf : A.ConvexHeight f)
      (hb : ∀ y, ¬ A.inside y → f y = g y) : ∀ y, f y ≤ M := by
    apply hf.boundary_bound
    intro y hy
    rw [hb y hy]
    exact hM (mem_image_of_mem _ (mem_univ _))
  have bdd (x : D) : BddAbove (S x) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨f, hf, hb, rfl⟩
    exact bound f hf hb x
  let u (x : D) := sSup (S x)
  have grow (f : D → ℝ) (hf : A.ConvexHeight f)
      (hb : ∀ y, ¬ A.inside y → f y = g y) (x : D) : f x ≤ u x :=
    le_csSup (bdd x) ⟨f, hf, hb, rfl⟩
  have hgrow := grow g hg (fun _ _ => rfl)
  have fixed (x : D) (hx : ¬ A.inside x) : u x = g x := by
    refine le_antisymm (csSup_le (ne x) ?_) (hgrow x)
    rintro _ ⟨f, _, hb, rfl⟩
    exact (hb x hx).le
  refine ⟨u, ⟨?_, ?_⟩, fixed, grow⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨_, ⟨f, hf, hb, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (ne x) ha
      exact ((tendsto_order.mp (hf.1.continuousAt (x := x)).tendsto).1 a hlt).mono
        (fun y h => h.trans_le (grow f hf hb y))
    · intro b hb
      obtain ⟨r, hr', hcone⟩ := A.radial_estimate hr x
      let w (y : D) := (M-u x) * dist y x / r + u x
      have hw : Continuous w :=
        ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _).add
          continuous_const
      have hw' : ∀ᶠ y in 𝓝 x, w y < b :=
        (tendsto_order.mp (hw.continuousAt (x := x)).tendsto).2 b (by simpa [w] using hb)
      have hg' : ∀ᶠ y in 𝓝 x, g y < b :=
        (tendsto_order.mp (hg.1.continuousAt (x := x)).tendsto).2 b ((hgrow x).trans_lt hb)
      have hnear : ∀ᶠ y in 𝓝 x, dist y x < r := ball_mem_nhds x hr'
      refine (hnear.and (hw'.and hg')).mono ?_
      rintro y ⟨hy, hwy, hgy⟩
      by_cases hi : A.inside y
      · refine lt_of_le_of_lt (csSup_le (ne y) ?_) hwy
        rintro _ ⟨f, hf, hf', rfl⟩
        exact hcone y hi hy f hf (u x) M (grow f hf hf' x) (bound f hf hf')
      · exact (fixed y hi).trans_lt hgy
  · intro x hx
    obtain ⟨r, hr', hm⟩ := A.uniform_midpoint x hx
    refine ⟨r, hr', ?_⟩
    intro y z hy hz hsum
    have h : u x ≤ (u y + u z) / 2 := by
      apply csSup_le (ne x)
      rintro _ ⟨f, hf, hb, rfl⟩
      linarith [hm f hf y z hy hz hsum, grow f hf hb y, grow f hf hb z]
    linarith

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.ConvexHeight.straight_secant
#print axioms GilbertPollak.Plane.Atlas.ConvexHeight.boundary_bound
#print axioms GilbertPollak.Plane.Atlas.uniform_midpoint
#print axioms GilbertPollak.Plane.Atlas.greatest_exists
