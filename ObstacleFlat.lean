import BankTrail

/-! When a replacement side goes straight back along the next bank,
the two sides must coincide and the trail ends there. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Metric
open scoped Topology

variable {a b c d e x : ℂ} {S : Set ℂ}

private theorem flat_coordinates (a b c x : ℂ) :
    area b c x • a + area c a x • b + area a b x • c =
      (area b c x + area c a x + area a b x) • x := by
  apply Complex.ext <;>
    simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem between_of_areas (zero : area a b x = 0)
    (left : 0 < area b c x) (right : 0 < area c a x) : x ∈ openSegment ℝ a b := by
  have he := flat_coordinates a b c x
  rw [zero, zero_smul, add_zero, add_zero] at he
  apply mem_openSegment_iff_div.mpr
  refine ⟨_, _, left, right, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, he,
    inv_smul_smul₀ (add_pos left right).ne']

/-- If d is strictly inside the clear side ac, a short step from d along
any outgoing bank stays on the line ac. A strict turn there is impossible. -/
private theorem no_turn_inside (h : Corner S a b c) (clean : Clear S a c)
    (flat : area a c d = 0) (hd : d ∈ openSegment ℝ a c)
    (turn : Corner S c d e) (out : segment ℝ d e ⊆ S) : False := by
  let f (s : ℝ) := d + s • (e-d)
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have tend : Filter.Tendsto f (𝓝 0) (𝓝 d) := by
    simpa [f] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp (tend.eventually (clean d hd))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr zero_lt_one)
  have mem : f s ∈ S := by
    apply out
    rw [segment_eq_image']
    exact ⟨s, ⟨hs.le, hs'.le.trans (min_le_right _ _)⟩, rfl⟩
  have he := near (show dist s 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hs'.trans_le (min_le_left _ _)) mem
  have det : area a c d * area b c (f s) =
      area a b c * area c d (f s) + area a c (f s) * area b c d := by
    simp only [area, wedge, Complex.sub_re, Complex.sub_im]
    ring
  have step : area c d (f s) = s * area c d e := by
    simp only [f, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [flat, he, zero_mul, zero_mul, add_zero, step] at det
  exact (mul_pos h.turn (mul_pos hs turn.turn)).ne det

theorem flat_finish {a b c d t : ℂ} {L : List ℂ} {S : Set ℂ} {P : Finset ℂ}
    (ha : a ∈ P) (ht : t ∈ P) (h : Corner S a b c) (k : Corner S b c d)
    (rest : Trail S P c d L t) (clean : Clear S a c)
    (free : ∀ x ∈ openSegment ℝ a c, x ∉ P) (flat : area a c d = 0)
    (no : L ≠ [] → d ∉ P) : d = a ∧ L = [] ∧ t = a := by
  have hca : area c a d = 0 := by rw [reverse c a d, flat, neg_zero]
  rcases lt_trichotomy (area a b d) 0 with beyond | same | short
  · have hcd : area c d a = 0 := by rw [← cycle a c d, flat]
    have hdb : 0 < area d b a := by rw [cycle d b a, reverse b a d]; exact neg_pos.mpr beyond
    have hbc : 0 < area b c a := by rw [← cycle a b c]; exact h.turn
    exact (rest.first.free a (between_of_areas hcd hdb hbc) ha).elim
  · have he := flat_coordinates a b c d
    simp only [hca, same, zero_smul, add_zero] at he
    have eq : a = d := smul_right_injective ℂ k.turn.ne' he
    have empty : L = [] := by
      by_contra hn
      exact no hn (eq ▸ ha)
    subst L
    cases rest with
    | last => exact ⟨eq.symm, rfl, eq.symm⟩
  · have hd : d ∈ openSegment ℝ a c := by
      rw [openSegment_symm]
      exact between_of_areas hca short k.turn
    cases rest with
    | last => exact (free d hd ht).elim
    | step _ turn tail => exact (no_turn_inside h clean flat hd turn tail.first.sub).elim

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.flat_finish
