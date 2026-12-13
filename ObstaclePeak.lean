import Obstacle

/-!
Finding a terminal in an obstructed corner.

Maximize the height over the closing side, then maximize a second
linear coordinate on that level. Points entering the closure on the
two original side lines are excluded by the clearance and vacancy
conditions. At a nonterminal, the peak law would allow a further
step along the level line.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Metric Set
open scoped Topology

variable {S : Set ℂ} {P : Finset ℂ} {a b c x : ℂ}

private theorem area_coordinates (a b c x : ℂ) :
    area b c x • a + area c a x • b + area a b x • c =
      (area b c x + area c a x + area a b x) • x := by
  apply Complex.ext <;>
    simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem on_open_side (hz : area a b x = 0)
    (hl : 0 < area b c x) (hr : 0 < area c a x) : x ∈ openSegment ℝ a b := by
  have he := area_coordinates a b c x
  rw [hz, zero_smul, add_zero, add_zero] at he
  apply mem_openSegment_iff_div.mpr
  refine ⟨_, _, hl, hr, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, he,
    inv_smul_smul₀ (add_pos hl hr).ne']

/-- At positive height, passing to the closure of the part of S in
the angle introduces no point on either side line. -/
private theorem strict_angle (h : Corner S a b c)
    (hx : x ∈ closure {z ∈ S | InAngle a b c z}) (hp : 0 < area c a x) :
    InAngle a b c x := by
  have ha : 0 ≤ area a b x := by
    exact closure_minimal
      (show {z ∈ S | InAngle a b c z} ⊆ {z | 0 ≤ area a b z} from fun _ hz => hz.2.1.le)
      (isClosed_le continuous_const (area_continuous _ _)) hx
  have hb : 0 ≤ area b c x := by
    exact closure_minimal
      (show {z ∈ S | InAngle a b c z} ⊆ {z | 0 ≤ area b c z} from fun _ hz => hz.2.2.le)
      (isClosed_le continuous_const (area_continuous _ _)) hx
  have freq := mem_closure_iff_frequently.mp hx
  rcases ha.eq_or_lt with he | h₁
  · rcases hb.eq_or_lt with he' | h₂
    · have hcoord := area_coordinates a b c x
      rw [← he, ← he', zero_smul, zero_smul, zero_add, add_zero, zero_add, add_zero] at hcoord
      have hbx : b = x := smul_right_injective ℂ hp.ne' hcoord
      subst x
      exact (freq (h.empty.mono (fun _ hy hz => hy hz.1 hz.2))).elim
    · have clear := h.ab x (on_open_side he.symm h₂ hp)
      exact (freq (clear.mono (fun _ hy hz => hz.2.1.ne' (hy hz.1)))).elim
  · rcases hb.eq_or_lt with he | h₂
    · have clear := h.bc x (on_open_side he.symm hp h₁)
      exact (freq (clear.mono (fun _ hy hz => hz.2.2.ne' (hy hz.1)))).elim
    · exact ⟨h₁, h₂⟩

/-- A positive step parallel to the closing side preserves height and
strictly increases the coordinate measured from the first side. -/
private theorem level_step (hturn : 0 < area a b c)
    (hn : ∀ᶠ y in 𝓝 x, InAngle a b c y ∧ (area c a y = area c a x → y ∈ S)) :
    ∃ y ∈ S, InAngle a b c y ∧ area c a y = area c a x ∧ area a b x < area a b y := by
  let path (t : ℝ) := x + t • (c - a)
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto path (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [path] using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨d, hd, hnear⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hn)
  obtain ⟨t, hpos, hsmall⟩ := exists_between hd
  obtain ⟨hang, hS⟩ := hnear (show dist t 0 < d by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hpos])
  have he : area c a (path t) = area c a x := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he' : area a b (path t) = area a b x + t * area a b c := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  exact ⟨path t, hS he, hang, he, he'.symm ▸ lt_add_of_pos_right _ (mul_pos hpos hturn)⟩

/-- If the angle contains an obstruction of positive height, one of
the terminals in the open angle attains its maximum height. -/
theorem peak (hs : IsCompact S) (law : PeakLaw S P) (h : Corner S a b c)
    (ex : ∃ x ∈ S, InAngle a b c x ∧ 0 < area c a x) :
    ∃ z ∈ P, InAngle a b c z ∧ 0 < area c a z ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z := by
  let T := closure {x ∈ S | InAngle a b c x}
  have hsub : T ⊆ S := closure_minimal (fun _ hx => hx.1) hs.isClosed
  have hT : IsCompact T := hs.of_isClosed_subset isClosed_closure hsub
  obtain ⟨x, hx, hangle, hpos⟩ := ex
  have hxT : x ∈ T := subset_closure ⟨hx, hangle⟩
  obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn ⟨x, hxT⟩ (area_continuous c a).continuousOn
  let F := {t ∈ T | area c a t = area c a y}
  have hF : IsCompact F := hT.of_isClosed_subset
    (isClosed_closure.inter (isClosed_eq (area_continuous c a) continuous_const))
    (fun _ ht => ht.1)
  obtain ⟨z, hz, hbest⟩ := hF.exists_isMaxOn ⟨y, hy, rfl⟩ (area_continuous a b).continuousOn
  have htop : ∀ t ∈ S, InAngle a b c t → area c a t ≤ area c a z := by
    intro t ht hang
    exact (hmax (show t ∈ T from subset_closure ⟨ht, hang⟩)).trans_eq hz.2.symm
  have hzpos := hpos.trans_le (htop x hx hangle)
  have hzang := strict_angle h hz.1 hzpos
  refine ⟨z, ?_, hzang, hzpos, htop⟩
  by_contra hn
  have hne : c ≠ a := by
    intro he
    have ht := h.turn
    rw [he] at ht
    simp [area, wedge] at ht
  have hnear : ∀ᶠ t in 𝓝 z, InAngle a b c t :=
    ((tendsto_order.mp ((area_continuous a b).continuousAt (x := z)).tendsto).1 0 hzang.1).and
      ((tendsto_order.mp ((area_continuous b c).continuousAt (x := z)).tendsto).1 0 hzang.2)
  have hline := law c a hne z (hsub hz.1) hn
    (hnear.mono (fun t ht hs' => htop t hs' ht))
  obtain ⟨w, hw, hwangle, he, hlt⟩ := level_step h.turn (hnear.and hline)
  exact hlt.not_ge (hbest (show w ∈ F from
    ⟨subset_closure ⟨hw, hwangle⟩, he.trans hz.2⟩))

end GilbertPollak.Plane.Gap

#print axioms GilbertPollak.Plane.Gap.peak
