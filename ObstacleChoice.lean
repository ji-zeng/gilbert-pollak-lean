import ObstaclePeak

/-!
The choice at a corner. A positive obstruction gives a highest terminal.
At height zero a terminal on the proposed side can itself be chosen.
In the remaining case the maximum law gives clearance along that side.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S : Set ℂ} {P : Finset ℂ} {a b c x : ℂ}

private theorem base_values (ht : 0 < area a b c) (hx : x ∈ openSegment ℝ a c) :
    InAngle a b c x ∧ area c a x = 0 := by
  obtain ⟨s, t, hs, ht', hsum, rfl⟩ := hx
  have hab : area a b (s • a + t • c) = t * area a b c := by
    rw [show s = 1 - t by linarith]
    simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hbc : area b c (s • a + t • c) = s * area a b c := by
    rw [show t = 1 - s by linarith]
    simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  refine ⟨⟨(mul_pos ht' ht).trans_eq hab.symm, (mul_pos hs ht).trans_eq hbc.symm⟩, ?_⟩
  linarith [split a b c (s • a + t • c), congrArg (fun r : ℝ => r * area a b c) hsum]

/-- In the absence of a terminal or a higher obstacle, every contact
in the open closing segment is locally confined to its line. -/
private theorem closing_clear (hs : IsClosed S) (line : MaxLaw S P) (ht : 0 < area a b c)
    (none : ∀ x ∈ openSegment ℝ a c, x ∉ P)
    (bound : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) : Clear S a c := by
  intro x hx
  by_cases hxS : x ∈ S
  · obtain ⟨hang, he⟩ := base_values ht hx
    have hne : c ≠ a := by
      intro h
      rw [h] at ht
      simp [area, wedge] at ht
    have near : ∀ᶠ y in 𝓝 x, InAngle a b c y :=
      (Tendsto.eventually_lt tendsto_const_nhds (area_continuous a b).continuousAt hang.1).and
        (Tendsto.eventually_lt tendsto_const_nhds (area_continuous b c).continuousAt hang.2)
    have hmax := line c a hne x hxS (none x hx)
      (near.mono (fun y hy hyS => (bound y hyS hy).trans_eq he.symm))
    refine hmax.mono ?_
    intro y hy hyS
    rw [reverse a c y, hy hyS, he, neg_zero]
  · exact (eventually_mem_set.mpr (hs.isOpen_compl.mem_nhds hxS)).mono
      (fun _ hy hyS => (hy hyS).elim)

/-- Choose a terminal at maximum nonnegative height inside the angle
or certify that the closing side is clear and contains no terminal
in its relative interior. -/
theorem next_move (hs : IsCompact S) (law : PeakLaw S P) (line : MaxLaw S P)
    (h : Corner S a b c) :
    (∃ z ∈ P, InAngle a b c z ∧ 0 ≤ area c a z ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) ∨
    (Clear S a c ∧ (∀ x ∈ openSegment ℝ a c, x ∉ P) ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) := by
  by_cases ex : ∃ x ∈ S, InAngle a b c x ∧ 0 < area c a x
  · obtain ⟨z, hz, hang, hp, htop⟩ := peak hs law h ex
    exact .inl ⟨z, hz, hang, hp.le, htop⟩
  have bound (x : ℂ) (hx : x ∈ S) (hang : InAngle a b c x) : area c a x ≤ 0 :=
    le_of_not_gt (fun hp => ex ⟨x, hx, hang, hp⟩)
  by_cases side : ∃ z ∈ openSegment ℝ a c, z ∈ P
  · obtain ⟨z, hz, hzP⟩ := side
    obtain ⟨hang, he⟩ := base_values h.turn hz
    exact .inl ⟨z, hzP, hang, he.ge, fun x hx hi => (bound x hx hi).trans_eq he.symm⟩
  have none (x : ℂ) (hx : x ∈ openSegment ℝ a c) : x ∉ P :=
    fun hp => side ⟨x, hx, hp⟩
  exact .inr ⟨closing_clear hs.isClosed line h.turn none bound, none, bound⟩

end GilbertPollak.Plane.Gap

#print axioms GilbertPollak.Plane.Gap.next_move
