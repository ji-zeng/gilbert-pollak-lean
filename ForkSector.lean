import Obstacle

/-!
The three sectors of a fork in an embedded full tree. The reciprocal
triangle determines the cyclic orientation. Near the junction the
embedding leaves only the three initial segments.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
namespace Embedded

open scoped Topology
open Gap

variable {u : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j k : ℕ}
    {a b c d : ℂ} {E F : Rows.Edges} {P Q : Finset ℂ} {l r : ℝ} {S U : Set ℂ}

private theorem segment_closed (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (continuous_const.add
    (continuous_id.smul continuous_const))).isClosed

private theorem drawing_closed (T : Embedded u p X Y i j E a b P l S) : IsClosed S := by
  induction T with
  | tip => exact segment_closed _ _
  | fork _ _ _ _ _ _ _ _ _ hl hr => exact (segment_closed _ _).union (hl.union hr)

/-- The compact branches beyond the first segment miss the anchor. -/
private theorem near_anchor (T : Embedded u p X Y i j E a b P l S) :
    ∀ᶠ x in 𝓝 a, x ∈ S → x ∈ segment ℝ a b := by
  cases T with
  | tip => exact Filter.Eventually.of_forall (fun _ hx => hx)
  | @fork i k j E F a b c d P Q l r S U h _ tl tr _ _ _ _ stem =>
    have hn : a ∉ S ∪ U := fun ha => h (stem a (left_mem_segment ℝ a b) ha)
    have ho := (tl.drawing_closed.union tr.drawing_closed).isOpen_compl
    exact (Filter.eventually_mem_set.mpr (ho.mem_nhds hn)).mono
      (fun _ hx hmem => hmem.resolve_right hx)

/-- The wedge of the two child rays is the positive determinant
increment times the hexagon inradius. -/
private theorem child_wedge (hu : ‖u‖ = 1)
    (tl : Embedded u p X Y i k E b c P l S)
    (tr : Embedded u p X Y k j F b d Q r U)
    (pos : Rows.det X Y i j < Rows.det X Y i k + Rows.det X Y k j) :
    0 < wedge (ray b c) (ray b d) := by
  rw [← tl.layout.base, ← tr.layout.base, vec_sub, vec_sub, wedge_vec hu]
  apply mul_pos rho_pos
  have hn : 0 < (X i - X k) * (Y k - Y j) - (Y i - Y k) * (X k - X j) := by
    unfold Rows.det at pos
    linarith
  exact_mod_cast hn

private theorem cyclic_wedge {x y z : ℂ} (bal : x + y + z = 0) :
    wedge x y = wedge y z ∧ wedge z x = wedge y z := by
  have hx : x = -(y+z) := calc
    x = (x+y+z) - (y+z) := by abel
    _ = -(y+z) := by rw [bal, zero_sub]
  rw [hx]
  simp only [wedge, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
  constructor <;> ring

private theorem ray_scale {x y : ℂ} (h : x ≠ y) : y-x = dist x y • ray x y := by
  have hn : (↑(dist x y) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  rw [Complex.real_smul, ray, mul_div_cancel₀ _ hn]

private theorem positive_turn (ha : b ≠ a) (hc : b ≠ c)
    (h : 0 < wedge (ray b a) (ray b c)) : 0 < area c b a := by
  rw [cycle, area, ray_scale ha, ray_scale hc]
  have he (v w : ℂ) (s t : ℝ) : wedge (s • v) (t • w) = s * t * wedge v w := by
    simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he]
  exact mul_pos (mul_pos (dist_pos.mpr ha) (dist_pos.mpr hc)) h

private theorem segment_area {x : ℂ} (c : ℂ) (hx : x ∈ segment ℝ b d) :
    ∃ t : ℝ, 0 ≤ t ∧ area b c x = t * area b c d := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t, ht.1, ?_⟩
  simp only [area, add_sub_cancel_left, wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem rotate_or {A B C : Prop} (h : A ∨ B ∨ C) : B ∨ C ∨ A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- The two boundary rays give area zero. The third ray lies on the
other side of the supporting line of the incoming edge. -/
private theorem avoids_angle {x : ℂ} (ht : 0 < area d b c)
    (hx : x ∈ segment ℝ b a ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ b d) :
    ¬ InAngle c b a x := by
  rintro ⟨hc, ha⟩
  rcases hx with hx | hx | hx
  · obtain ⟨t, _, he⟩ := segment_area a hx
    have hz : area b a a = 0 := by unfold area wedge; ring
    rw [he, hz, mul_zero] at ha
    exact lt_irrefl _ ha
  · obtain ⟨t, _, he⟩ := segment_area c hx
    have hz : area b c c = 0 := by unfold area wedge; ring
    rw [reverse, he, hz, mul_zero, neg_zero] at hc
    exact lt_irrefl _ hc
  · obtain ⟨t, ht₀, he⟩ := segment_area c hx
    rw [reverse, he] at hc
    rw [cycle] at ht
    exact hc.not_ge (neg_nonpos.mpr (mul_nonneg ht₀ ht.le))

/-- The order on the reciprocal triangle fixes all three strict turns.
The corresponding open sectors are locally free of the whole fork. -/
theorem fork_angles (hu : ‖u‖ = 1) (hab : a ≠ b)
    (tl : Embedded u p X Y i k E b c P l S)
    (tr : Embedded u p X Y k j F b d Q r U)
    (bal : ray b a + ray b c + ray b d = 0)
    (pos : Rows.det X Y i j < Rows.det X Y i k + Rows.det X Y k j) :
    let V := segment ℝ a b ∪ (S ∪ U)
    (0 < area c b a ∧ Vacant V c b a) ∧ (0 < area d b c ∧ Vacant V d b c) ∧
      (0 < area a b d ∧ Vacant V a b d) := by
  have hbc := tl.layout.full.ne
  have hbd := tr.layout.full.ne
  have hw := child_wedge hu tl tr pos
  obtain ⟨hw₁, hw₂⟩ := cyclic_wedge bal
  have h₁ := positive_turn hab.symm hbc (by rwa [hw₁])
  have h₂ := positive_turn hbc hbd hw
  have h₃ := positive_turn hbd hab.symm (by rwa [hw₂])
  let V := segment ℝ a b ∪ (S ∪ U)
  have hnear : ∀ᶠ x in 𝓝 b, x ∈ V →
      x ∈ segment ℝ b a ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ b d := by
    refine (tl.near_anchor.and tr.near_anchor).mono ?_
    rintro x ⟨hl, hr⟩ (hx | hx | hx)
    · exact Or.inl (by rwa [segment_symm])
    · exact Or.inr (Or.inl (hl hx))
    · exact Or.inr (Or.inr (hr hx))
  exact ⟨⟨h₁, hnear.mono (fun _ h hx => avoids_angle h₂ (h hx))⟩,
    ⟨h₂, hnear.mono (fun _ h hx => avoids_angle h₃ (rotate_or (h hx)))⟩,
    ⟨h₃, hnear.mono (fun _ h hx => avoids_angle h₁ (rotate_or (rotate_or (h hx))))⟩⟩

end Embedded
end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Embedded.fork_angles
