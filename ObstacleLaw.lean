import Obstacle
import Mathlib.Analysis.Convex.Basic

/-!
Local maxima of signed area on a positive balanced tree.

At an interior point of a segment a local maximum requires constant
area along the segment. Its neighborhood in the level line then lies
on the segment. At a junction all three outward derivatives would have
to vanish, which is impossible for three balanced unit vectors.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Embedded
open Gap Set Metric Filter Rows
open scoped Classical Topology

variable {a b c d x y u v : ℂ} {P Q : Finset ℂ} {S U : Set ℂ}

private def Maximum (S : Set ℂ) (u v x : ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S → area u v y ≤ area u v x

private theorem area_diff (u v x y : ℂ) :
    area u v y - area u v x = wedge (v-u) (y-x) := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem wedge_scale (z w : ℂ) (s : ℝ) :
    wedge z (s • w) = s * wedge z w := by
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Local maximality bounds each outward derivative, however short the
neighborhood on which the inequality holds. -/
private theorem direction_le (h : Maximum S u v x) (hs : segment ℝ x y ⊆ S) :
    wedge (v-u) (y-x) ≤ 0 := by
  let f (t : ℝ) := x + t • (y-x)
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have tend : Tendsto f (𝓝 0) (𝓝 x) := by
    simpa [f] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (tend.eventually h)
  let t := min r 1 / 2
  have hp : 0 < min r 1 := lt_min hr zero_lt_one
  have ht : 0 < t := half_pos hp
  have ht' : t < min r 1 := half_lt_self hp
  have hmem : f t ∈ S := by
    apply hs
    rw [segment_eq_image']
    exact ⟨t, ⟨ht.le, ht'.le.trans (min_le_right _ _)⟩, rfl⟩
  have hclose : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ht'.trans_le (min_le_left _ _)
  have he := sub_nonpos.mpr (hlocal hclose hmem)
  change area u v (x + t • (y-x)) - area u v x ≤ 0 at he
  rw [area_diff, add_sub_cancel_left, wedge_scale] at he
  exact nonpos_of_mul_nonpos_right he ht

private theorem ray_le (h : Maximum S u v x) (hne : x ≠ y) (hs : segment ℝ x y ⊆ S) :
    wedge (v-u) (ray x y) ≤ 0 := by
  have hd := dist_pos.mpr hne
  have hn : (↑(dist x y) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : dist x y • ray x y = y-x := by
    rw [Complex.real_smul]
    exact mul_div_cancel₀ _ hn
  have hh := direction_le h hs
  rw [← he, wedge_scale] at hh
  exact nonpos_of_mul_nonpos_right hh hd

private theorem projection_sign {z w : ℂ} (hw : ‖w‖ = 1) (hz : wedge z w = 0) :
    dot z w = ‖z‖ ∨ dot z w = -‖z‖ := by
  have he : (dot z w)^2 + (wedge z w)^2 = ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold dot wedge
    linear_combination (z.re^2 + z.im^2) * norm_id hw
  rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

private theorem junction (hab : b ≠ a) (hbc : b ≠ c) (hbd : b ≠ d)
    (bal : ray b a + ray b c + ray b d = 0)
    (ha : segment ℝ b a ⊆ S) (hc : segment ℝ b c ⊆ S) (hd : segment ℝ b d ⊆ S)
    (hne : u ≠ v) (h : Maximum S u v b) : False := by
  have h₁ := ray_le h hab ha
  have h₂ := ray_le h hbc hc
  have h₃ := ray_le h hbd hd
  have hsum : wedge (v-u) (ray b a) + wedge (v-u) (ray b c) + wedge (v-u) (ray b d) = 0 := by
    calc
      _ = wedge (v-u) (ray b a + ray b c + ray b d) := by
        simp only [wedge, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by simp [bal, wedge]
  have hdot : dot (v-u) (ray b a) + dot (v-u) (ray b c) + dot (v-u) (ray b d) = 0 := by
    calc
      _ = dot (v-u) (ray b a + ray b c + ray b d) := by
        simp only [dot, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by simp [bal, dot]
  have pa := projection_sign (z := v-u) (ray_norm hab) (by linarith)
  have pc := projection_sign (z := v-u) (ray_norm hbc) (by linarith)
  have pd := projection_sign (z := v-u) (ray_norm hbd) (by linarith)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rcases pa with pa | pa <;> rcases pc with pc | pc <;> rcases pd with pd | pd <;>
    linarith only [pa, pc, pd, hdot, hp]

private def coord (d z : ℂ) := dot d z / ‖d‖^2

/-- On a line the orthogonal projection reconstructs the point. -/
private theorem reconstruct {d z : ℂ} (hd : d ≠ 0) (hz : wedge d z = 0) :
    coord d z • d = z := by
  have hp : ‖d‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  unfold coord
  unfold wedge at hz
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hp,
        Complex.sq_norm, Complex.normSq_apply]
    unfold dot
    linear_combination d.im * hz
  · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hp,
        Complex.sq_norm, Complex.normSq_apply]
    unfold dot
    linear_combination -d.re * hz

private theorem parallel {d z w : ℂ} (hd : d ≠ 0)
    (hz : wedge d z = 0) (hw : wedge d w = 0) : wedge z w = 0 := by
  rw [← reconstruct hd hz, ← reconstruct hd hw]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem on_segment (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b)
    (hne : u ≠ v) (h : Maximum (segment ℝ a b) u v x) :
    ∀ᶠ y in 𝓝 x, y ∈ segment ℝ a b ↔ area u v y = area u v x := by
  have hseg := openSegment_subset_segment ℝ a b hx
  have cv := convex_segment (𝕜 := ℝ) a b
  have ha := direction_le h (cv.segment_subset hseg (left_mem_segment ℝ a b))
  have hb := direction_le h (cv.segment_subset hseg (right_mem_segment ℝ a b))
  rw [openSegment_eq_image'] at hx
  obtain ⟨t, ht, he⟩ := hx
  have h₁ : wedge (v-u) (a-x) = -(t * wedge (v-u) (b-a)) := by
    rw [← he]
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h₂ : wedge (v-u) (b-x) = (1-t) * wedge (v-u) (b-a) := by
    rw [← he]
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h₁, neg_nonpos] at ha
  rw [h₂] at hb
  have hw := le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr ht.2))
    (nonneg_of_mul_nonneg_right ha ht.1)
  have line (y : ℂ) (hy : y ∈ segment ℝ a b) : area u v y = area u v a := by
    rw [segment_eq_image'] at hy
    obtain ⟨s, _, rfl⟩ := hy
    rw [← sub_eq_zero, area_diff, add_sub_cancel_left, wedge_scale, hw, mul_zero]
  have hd := sub_ne_zero.mpr hab.symm
  have hproj : coord (b-a) (x-a) = t := by
    apply smul_left_injective ℝ hd
    have hcol : wedge (b-a) (x-a) = 0 := by
      rw [← he, add_sub_cancel_left, wedge_scale]
      simp [wedge, mul_comm]
    dsimp only
    rw [reconstruct hd hcol, ← he, add_sub_cancel_left]
  have hc : Continuous (fun y : ℂ => coord (b-a) (y-a)) := by
    unfold coord dot
    exact ((continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (Complex.continuous_im.comp (continuous_id.sub continuous_const)))).div_const _
  have near : ∀ᶠ y in 𝓝 x, coord (b-a) (y-a) ∈ Ioo (0 : ℝ) 1 :=
    (hc.continuousAt (x := x)).tendsto.eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (by rwa [hproj])))
  refine near.mono ?_
  intro y hy
  rw [line x hseg]
  refine ⟨line y, ?_⟩
  intro eq
  rw [← sub_eq_zero, area_diff] at eq
  have hz := parallel (sub_ne_zero.mpr hne.symm) hw eq
  rw [segment_eq_image']
  refine ⟨_, Ioo_subset_Icc_self hy, ?_⟩
  dsimp only
  rw [reconstruct hd hz, add_sub_cancel]

/-- Include points outside the piece in the local assertion. This lets
us combine pieces at a fork while retaining the same test point. -/
private def Regular (S : Set ℂ) (P : Finset ℂ) : Prop :=
  IsCompact S ∧ ∀ u v : ℂ, u ≠ v → ∀ x, x ∉ P → Maximum S u v x →
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S ∧ area u v y = area u v x

private theorem regular_segment (hab : a ≠ b) : Regular (segment ℝ a b) {a, b} := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  refine ⟨hc, ?_⟩
  intro u v huv x hx hm
  by_cases hs : x ∈ segment ℝ a b
  · have ha : a ≠ x := fun e => hx (by simp [e])
    have hb : b ≠ x := fun e => hx (by simp [e])
    have ho := mem_openSegment_of_ne_left_right ha hb hs
    refine (on_segment hab ho huv hm).mono ?_
    intro y hy
    simp only [hs, true_and, hy]
  · have he : ∀ᶠ y in 𝓝 x, y ∉ segment ℝ a b := hc.isClosed.isOpen_compl.mem_nhds hs
    exact he.mono fun y hy => by simp [hy, hs]

private theorem unite (hs : Regular S P) (hu : Regular U Q) :
    Regular (S ∪ U) (P ∪ Q) := by
  refine ⟨hs.1.union hu.1, ?_⟩
  intro u v hne x hx hm
  have ma : Maximum S u v x := hm.mono fun y hy hyS => hy (Or.inl hyS)
  have mb : Maximum U u v x := hm.mono fun y hy hyU => hy (Or.inr hyU)
  have ha := hs.2 u v hne x (fun hp => hx (Finset.mem_union_left _ hp)) ma
  have hb := hu.2 u v hne x (fun hq => hx (Finset.mem_union_right _ hq)) mb
  refine (ha.and hb).mono ?_
  rintro y ⟨hy, hy'⟩
  rw [mem_union, mem_union, hy, hy', or_and_right]

variable {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges} {l : ℝ}

private theorem initial_segment (T : Embedded u p X Y i j E a b P l S) :
    segment ℝ a b ⊆ S := by
  cases T with
  | tip => exact Subset.rfl
  | fork => exact subset_union_left

private theorem regular (T : Embedded u p X Y i j E a b P l S) :
    Regular S (insert a P) := by
  induction T with
  | tip h => exact regular_segment h
  | @fork i k j E F a b c d P Q l r S U h he L R hd bal hp _ _ ih ir =>
    have H := unite (regular_segment h) (unite ih ir)
    refine ⟨H.1, ?_⟩
    intro w z hwz x hx hm
    by_cases hxb : x = b
    · subst x
      exfalso
      refine junction h.symm L.layout.full.ne R.layout.full.ne bal ?_ ?_ ?_ hwz hm
      · rw [segment_symm]
        exact subset_union_left
      · exact fun _ hy => Or.inr (Or.inl (initial_segment L hy))
      · exact fun _ hy => Or.inr (Or.inr (initial_segment R hy))
    · have hxa : x ≠ a := fun e => hx (by simp [e])
      have hP : x ∉ P := fun e => hx (Finset.mem_insert_of_mem (Finset.mem_union_left _ e))
      have hQ : x ∉ Q := fun e => hx (Finset.mem_insert_of_mem (Finset.mem_union_right _ e))
      exact H.2 w z hwz x (by simp [hxa, hxb, hP, hQ]) hm

/-- The obstacle formed by a full embedded tree is compact. Near a
nonterminal local maximum it coincides with the area level line. -/
theorem obstacle_laws (T : Embedded u p X Y i j E a b P l S) :
    IsCompact S ∧ Gap.MaxLaw S (insert a P) ∧ Gap.PeakLaw S (insert a P) := by
  obtain ⟨hc, law⟩ := regular T
  refine ⟨hc, ?_, ?_⟩
  · intro w z hwz x _ hn hm
    exact (law w z hwz x hn hm).mono fun _ he hy => (he.mp hy).2
  · intro w z hwz x hx hn hm
    exact (law w z hwz x hn hm).mono fun _ he hy => he.mpr ⟨hx, hy⟩

end GilbertPollak.Plane.Embedded

#print axioms GilbertPollak.Plane.Embedded.obstacle_laws
