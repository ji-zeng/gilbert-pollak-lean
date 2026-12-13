import Pieces
import Ends

/-!
Straight side data for the initial height.

Finite closedness of the bank cover makes a unique gap persist in a
neighborhood. A boundary chart may be restricted to that neighborhood,
where the affine formula of the gap gives the boundary trace.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Metric Filter
open scoped Topology

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {M : Finset D}

/-- Every gap containing a sufficiently close point also contains x.
In particular, at a uniquely covered point the same gap is unique nearby. -/
theorem Banks.local_gap (B : Banks R A) {x : D} {i : ℕ}
    (h : ∀ j, B.gap j x → j = i) :
    ∃ r > 0, ∀ z ∈ ball x r, B.gap i z ∧ ∀ j, B.gap j z → j = i := by
  have near : ∀ᶠ z in 𝓝 x, ∀ j ∈ Finset.range (R.n + 1), B.gap j z → B.gap j x := by
    rw [Filter.eventually_all_finset]
    intro j _
    by_cases hj : B.gap j x
    · exact Eventually.of_forall fun _ _ => hj
    · have hnot : ∀ᶠ z in 𝓝 x, ¬ B.gap j z := (B.closed j).isOpen_compl.mem_nhds hj
      exact hnot.mono fun _ hz hgap => (hz hgap).elim
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff_ball.mp near
  refine ⟨r, hr, ?_⟩
  intro z hz
  have uniq (j : ℕ) (hj : B.gap j z) : j = i :=
    h j (hnear z hz j (Finset.mem_range.mpr (Nat.lt_succ_of_le (B.finite j z hj))) hj)
  obtain ⟨j, hj⟩ := B.cover z
  exact ⟨uniq j hj ▸ hj, uniq⟩

private def sideForm (u : ℂ) (x y : ℝ) : ℂ →L[ℝ] ℝ :=
  ((vec u x y).im / rho) • Complex.reCLM - ((vec u x y).re / rho) • Complex.imCLM

private theorem sideForm_apply (u : ℂ) (x y : ℝ) (z : ℂ) :
    sideForm u x y z = form u x y z := by
  change ((vec u x y).im / rho) * z.re - ((vec u x y).re / rho) * z.im = _
  unfold form wedge
  ring

/-- The gap formula supplies the required continuous linear functional,
including on the straight edge of the half-disk. -/
theorem Banks.side_data (B : Banks R A) (rim : Rim B M)
    (h : ∀ a, ¬ A.inside a → a ∉ M → ∃ (C : A.SideChart a) (i : ℕ),
      ∀ z ∈ Metric.ball a C.r, B.gap i z) : A.StraightSides B.old M := by
  refine ⟨B.old_continuous, rim.onBoundary, ?_⟩
  intro x hx hm
  obtain ⟨C, i, hi⟩ := h x hx hm
  obtain ⟨c, hc⟩ := B.old_affine i
  refine ⟨C, sideForm R.u (R.X i) (R.Y i), ?_⟩
  intro z hz _
  have hmem : C.lift z ∈ ball x C.r := by
    rw [← C.image]
    exact ⟨z, hz, rfl⟩
  rw [hc _ (hi _ hmem), hc _ (hi _ (mem_ball_self C.pos)),
      C.dev z hz, form_add, sideForm_apply]
  ring

/-- Restriction to a smaller radius preserves the centered half-disk
coordinates because the lift is isometric and sends zero to x. -/
theorem Atlas.SideChart.shrink_to {x : D} (C : A.SideChart x) {s : ℝ} (hs : 0 < s) :
    ∃ C' : A.SideChart x, C'.r ≤ s := by
  let r := min C.r s
  have hr : r ≤ C.r := min_le_left _ _
  have sub : Atlas.halfDisk C.N r ⊆ Atlas.halfDisk C.N C.r :=
    fun _ hz => ⟨ball_subset_ball hr hz.1, hz.2⟩
  have hz : (0 : ℂ) ∈ Atlas.halfDisk C.N C.r := ⟨mem_ball_self C.pos, by simp⟩
  have length (z : ℂ) (h : z ∈ Atlas.halfDisk C.N C.r) :
      dist (C.lift z) x = dist z 0 := by
    simpa only [C.center] using C.iso z h 0 hz
  have image : C.lift '' Atlas.halfDisk C.N r = ball x r := by
    ext y
    constructor
    · rintro ⟨z, h, rfl⟩
      rw [mem_ball, length z (sub h)]
      exact h.1
    · intro hy
      have h := ball_subset_ball hr hy
      rw [← C.image] at h
      obtain ⟨z, h, rfl⟩ := h
      rw [mem_ball, length z h] at hy
      exact ⟨z, ⟨hy, h.2⟩, rfl⟩
  exact ⟨⟨r, lt_min C.pos hs, C.N, C.nonzero, C.lift,
    fun z h w hw => C.iso z (sub h) w (sub hw),
    fun z h => C.dev z (sub h), fun z h => C.inside z (sub h), image⟩, min_le_right _ _⟩

/-- It suffices to have a chart and unique gap membership at the
unmarked boundary point itself. -/
theorem Banks.side_data_of_unique (B : Banks R A) (rim : Rim B M)
    (h : ∀ x, ¬ A.inside x → x ∉ M → Nonempty (A.SideChart x) ∧ ∃! i, B.gap i x) :
    A.StraightSides B.old M := by
  apply B.side_data rim
  intro x hx hm
  obtain ⟨⟨C⟩, i, _, hi⟩ := h x hx hm
  obtain ⟨s, hs, hgap⟩ := B.local_gap hi
  obtain ⟨C', hr⟩ := C.shrink_to hs
  exact ⟨C', i, fun z hz => (hgap z (ball_subset_ball hr hz)).1⟩

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Banks.local_gap
#print axioms GilbertPollak.Plane.Banks.side_data
#print axioms GilbertPollak.Plane.Banks.side_data_of_unique
