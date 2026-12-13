import Jump
import WallTube
import LinkChart
import Cocycle

/-!
A normalized jump across one open chord.

Use the complement of the chord and an intrinsic tube as an open cover
of the disk interior. The sign of the transverse coordinate gives an
integer transition on the overlap. Its two local lifts differ by that
transition. The lift on the tube is constant along the chord, which
allows one normalization on the whole chord.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

private theorem indicator_continuous {X : Type} [TopologicalSpace X] {T : Set X}
    (W : X → ℝ) (hc : Continuous W) (hn : ∀ x ∈ T, W x ≠ 0) :
    ContinuousOn (fun x => if 0 < W x then (1 : ℤ) else 0) T := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have ht := tendsto_order.mp (hc.continuousAt (x := x)).tendsto
  rcases lt_or_gt_of_ne (hn x hx) with h | h
  · have h₀ : ContinuousAt (fun _ : X => (0 : ℤ)) x := continuousAt_const
    exact h₀.congr ((ht.2 0 h).mono (fun _ hy => (ite_eq_right hy.not_gt).symm))
  · have h₁ : ContinuousAt (fun _ : X => (1 : ℤ)) x := continuousAt_const
    exact h₁.congr ((ht.1 0 h).mono (fun _ hy => (ite_eq_left hy).symm))

/-- Convert a continuous integer label on an open part of the subtype
to a function on the ambient metric space, locally constant on that part. -/
private theorem ambient_label {D : Type} [MetricSpace D] {I W : Set D}
    (ho : IsOpen W) (hi : W ⊆ I) (G : I → ℤ)
    (hc : ContinuousOn G (((↑) : I → D) ⁻¹' W)) :
    ∃ g : D → ℤ, (∀ x : I, g x.val = G x) ∧
      ∀ x ∈ W, ∃ r > 0, ∀ y ∈ ball x r, y ∈ W ∧ g y = g x := by
  classical
  let g (x : D) := if h : x ∈ I then G ⟨x, h⟩ else 0
  have he (x : I) : g x.val = G x := by simp [g, x.property]
  refine ⟨g, he, ?_⟩
  intro x hx
  let x' : I := ⟨x, hi hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨d, hd, hnear⟩ := Metric.continuousOn_iff.mp hc x' hx 1 zero_lt_one
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro y hy
  obtain ⟨hyr, hyd⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hw := hball (mem_ball.mpr hyr)
  let y' : I := ⟨y, hi hw⟩
  have heq : G y' = G x' := by
    by_contra hn
    exact (hnear y' hw hyd).not_ge (Int.pairwise_one_le_dist hn)
  exact ⟨hw, (he y').trans (heq.trans (he x').symm)⟩

/-- A simply connected and locally path connected interior admits a
crossing number for each open wall, equal to one just to its left
and zero just to its right. -/
theorem jump_of_lift {D : Type} [MetricSpace D] (A : Atlas D)
    (lift : CircleLift {x | A.inside x})
    {S : Set D} {p q : D} (h : A.Wall S p q) : Nonempty (A.Jump S p q) := by
  let I := {x | A.inside x}
  let U := I \ S
  obtain ⟨V, hv, hSV, hVI, test⟩ := A.wall_tube h
  have hu : IsOpen U := by
    have hh := remainder_open (S := fun _ : Unit => S) (p := fun _ => p)
      (q := fun _ => q) (fun _ => h)
    simpa only [remainder, U, I, iUnion_const] using hh
  let W (z : D) := wedge (A.dev q - A.dev p) (A.dev z - A.dev p)
  have hc : Continuous W := by
    have ht : Continuous (fun z => A.dev z - A.dev p) := A.continuous.sub continuous_const
    exact (continuous_const.mul (Complex.continuous_im.comp ht)).sub
      (continuous_const.mul (Complex.continuous_re.comp ht))
  let U' := ((↑) : I → D) ⁻¹' U
  let V' := ((↑) : I → D) ⁻¹' V
  have cover (x : I) : x ∈ U' ∨ x ∈ V' := by
    by_cases hs : x.val ∈ S
    · exact .inr (hSV hs)
    · exact .inl ⟨x.property, hs⟩
  let f (x : I) := if 0 < W x.val then (1 : ℤ) else 0
  have hf : ContinuousOn f (U' ∩ V') := by
    apply indicator_continuous (fun x : I => W x.val) (hc.comp continuous_subtype_val)
    intro x hx he
    exact hx.1.2 ((test _ hx.2).mpr he)
  obtain ⟨G, H, hG, hH, hdiff⟩ := open_cocycle_of_lift lift U' V'
    (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val) cover f hf
  obtain ⟨g, hg, hgu⟩ := ambient_label hu (show U ⊆ I from fun _ hx => hx.1) G hG
  obtain ⟨k, hk, hkv⟩ := ambient_label hv hVI H hH
  have difference (z : D) (hz : z ∈ U) (hz' : z ∈ V) :
      g z - k z = if 0 < W z then (1 : ℤ) else 0 := by
    let z' : I := ⟨z, hz.1⟩
    exact (congrArg₂ (· - ·) (hg z') (hk z')).trans (hdiff z' ⟨hz, hz'⟩)
  obtain ⟨a, ha⟩ := wall_nonempty h
  have constant (z : D) (hz : z ∈ S) : k z = k a := by
    apply eq_on_preconnected (A.wall_linear h).1 k _ hz ha
    intro x hx
    obtain ⟨r, hr, hnear⟩ := hkv x (hSV hx)
    exact ⟨r, hr, fun y hy _ => (hnear y hy).2⟩
  have near (z : D) (hz : z ∈ S) :
      ∃ r > 0, ∀ w ∈ ball z r, W w ≠ 0 →
        g w - k a = if 0 < W w then (1 : ℤ) else 0 := by
    obtain ⟨r, hr, hnear⟩ := hkv z (hSV hz)
    refine ⟨r, hr, ?_⟩
    intro w hw hn
    obtain ⟨hwV, he⟩ := hnear w hw
    have hwU : w ∈ U := ⟨hVI hwV, mt (test w hwV).mp hn⟩
    rw [← constant z hz, ← he]
    exact difference w hwU hwV
  refine ⟨⟨fun x => g x - k a, ?_, ?_, ?_⟩⟩
  · intro x hi hs
    obtain ⟨r, hr, hnear⟩ := hgu x ⟨hi, hs⟩
    exact ⟨r, hr, fun y hy _ _ => congrArg (· - k a) (hnear y hy).2⟩
  · intro z hz
    obtain ⟨r, hr, hnear⟩ := near z hz
    refine ⟨r, hr, ?_⟩
    intro w hw hl _
    have hp : 0 < W w := hl
    exact (hnear w hw hp.ne').trans (ite_eq_left hp)
  · intro z hz
    obtain ⟨r, hr, hnear⟩ := near z hz
    refine ⟨r, hr, ?_⟩
    intro w hw hl _
    have hn : W w < 0 := (A.left_flip p q w).mp hl
    exact (hnear w hw hn.ne).trans (ite_eq_right hn.not_gt)

theorem jump_exists {D : Type} [MetricSpace D] (A : Atlas D)
    [SimplyConnectedSpace {x | A.inside x}] [LocallyPathConnectedSpace {x | A.inside x}]
    {S : Set D} {p q : D} (h : A.Wall S p q) : Nonempty (A.Jump S p q) :=
  A.jump_of_lift circle_lift h

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.jump_of_lift

#print axioms GilbertPollak.Plane.Atlas.jump_exists
