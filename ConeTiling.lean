import ConeDef
import MeshDarts
import MeshFaces

/-!
From a complete angular fan at a pasted vertex to a disk chart.
The fan separates open cones. To handle closed contacts, first
approximate one closed angle by its open angle. At an open matched
side, the two adjacent triangles already cover a neighborhood.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open scoped Classical Topology
open Set Gap Filter Metric

private theorem angle_approx {a b c z : ℂ} {Q : ℂ → Prop}
    (ht : 0 < area a b c) (hz : ClosedAngle a b c z) (hq : ∀ᶠ w in 𝓝 z, Q w) :
    ∃ w, InAngle a b c w ∧ Q w := by
  let path (t : ℝ) := z + t • (a - b + (c - b))
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hv : Tendsto path (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa [path] using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp (hv.eventually hq)
  obtain ⟨t, hpos, hsmall⟩ := exists_between hr
  refine ⟨path t, ?_, hnear (show dist t 0 < r by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hpos])⟩
  have h₁ : area a b (path t) = area a b z + t * area a b c := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h₂ : area b c (path t) = area b c z + t * area a b c := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [InAngle, h₁, h₂]
  exact ⟨add_pos_of_nonneg_of_pos hz.1 (mul_pos hpos ht),
    add_pos_of_nonneg_of_pos hz.2 (mul_pos hpos ht)⟩

private theorem angle_triangle {U : Set ℂ} {a b c z : ℂ} (cv : Convex ℝ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hp : 0 < area b c z) (hz : ClosedAngle c a b z) : z ∈ U := by
  let u := area b c z
  let v := area c a z
  let w := area a b z
  have he : u • a + v • b + w • c = (u+v+w) • z := coords a b c z
  have huv : 0 < u+v := add_pos_of_pos_of_nonneg hp hz.1
  have hs : 0 < u+v+w := add_pos_of_pos_of_nonneg huv hz.2
  have hy : (u+v)⁻¹ • (u • a + v • b) ∈ U := by
    rw [smul_add, smul_smul, smul_smul]
    exact cv ha hb (mul_nonneg (inv_nonneg.mpr huv.le) hp.le)
      (mul_nonneg (inv_nonneg.mpr huv.le) hz.1) (by rw [← mul_add, inv_mul_cancel₀ huv.ne'])
  have ht := cv hy hc (mul_nonneg (inv_nonneg.mpr hs.le) huv.le)
    (mul_nonneg (inv_nonneg.mpr hs.le) hz.2) (by rw [← mul_add, inv_mul_cancel₀ hs.ne'])
  change ((u+v+w)⁻¹ * (u+v)) • _ + ((u+v+w)⁻¹ * w) • c ∈ U at ht
  rw [mul_smul, mul_smul, smul_inv_smul₀ huv.ne', ← smul_add, he, inv_smul_smul₀ hs.ne'] at ht
  exact ht

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)
variable {x y : G.Index} {d e : Fin 3} {u : G.Point} {z : ℂ}

private theorem through_corner (fan : G.diskFan u) (hx : u ∈ G.seams.part x) :
    ∃ d, G.corner x d = u := by
  obtain ⟨v, k, hk, _⟩ := fan.1 (G.seams.pos u)
  rw [← hk] at hx ⊢
  exact G.corner_transport hx

private theorem in_cone (d : Fin 3) (hx : z ∈ G.triangle x) : G.closedCone x d z := by
  have h := G.side_support x (d+2) hx
  rw [show d+2+1 = d by fin_cases d <;> rfl] at h
  exact ⟨h, G.side_support x d hx⟩

private theorem cone_approx {Q : ℂ → Prop} (hz : G.closedCone x d z)
    (hq : ∀ᶠ w in 𝓝 z, Q w) : ∃ w, G.openCone x d w ∧ Q w := by
  have h := G.cyclic x d
  rw [cycle, cycle] at h
  exact angle_approx h hz hq

/-- In a fan even a closed cone cannot meet the open cone of a different tile. -/
private theorem open_closed_eq (fan : G.diskFan u)
    (hx : G.corner x d = u) (hy : G.corner y e = u)
    (hz : G.openCone x d z) (hw : G.closedCone y e z) : x = y := by
  have near : ∀ᶠ w in 𝓝 z, G.openCone x d w :=
    (Tendsto.eventually_lt tendsto_const_nhds (area_continuous _ _).continuousAt hz.1).and
      (Tendsto.eventually_lt tendsto_const_nhds (area_continuous _ _).continuousAt hz.2)
  obtain ⟨w, hwy, hwx⟩ := G.cone_approx hw near
  exact fan.2 x y d e hx hy w hwx hwy

/-- Near a matched side the two tiles cover both half-planes. Any incident
cone reaching that open side has strict points in at least one of the
two closed tiles, so it must be one of the two. -/
private theorem side_contact (hs : G.Simple) (hp : G.bankPairs) (hu : G.inside u)
    (fan : G.diskFan u) (hx : G.ClosedSide x d u) (hy : G.corner y e = u)
    (hz : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (hw : G.closedCone y e z) : x = y ∨ ∃ f, G.Match x y d f := by
  have ho : ¬ G.outside x d := fun h => hu ⟨x, d, h, hx⟩
  obtain ⟨v, f, m, _, _⟩ := G.mate hs hp ho
  obtain ⟨i, hi⟩ := G.through_corner fan hx.1
  obtain ⟨j, hj⟩ := G.through_corner fan (G.matched_mem m hx)
  have hz' : z ∈ openSegment ℝ (G.site v f) (G.site v (f+1)) := by
    rwa [m.1, m.2.1, openSegment_symm] at hz
  obtain ⟨w, hwy, h₁, h₂⟩ := G.cone_approx hw ((G.side_local hz).and (G.side_local hz'))
  rcases le_total 0 (area (G.site x d) (G.site x (d+1)) w) with h | h
  · exact .inl (G.open_closed_eq fan hy hi hwy (G.in_cone i (h₁.mpr h))).symm
  · have hv : w ∈ G.triangle v := by
      apply h₂.mpr
      rw [← m.1, ← m.2.1, Gap.reverse]
      exact neg_nonneg.mpr h
    have he := G.open_closed_eq fan hy hj hwy (G.in_cone j hv)
    subst y
    exact .inr ⟨f, m⟩

/-- Keeping the opposite side strict removes both far endpoints.
The only remaining noncentral boundary contacts lie on open radial sides. -/
private theorem radial_contact (hx : z ∈ G.triangle x) (hz : z ≠ G.site x d)
    (ho : 0 < area (G.site x (d+1)) (G.site x (d+2)) z)
    (hn : ¬ G.openCone x d z) :
    ∃ i, G.ClosedSide x i (G.corner x d) ∧
      z ∈ openSegment ℝ (G.site x i) (G.site x (i+1)) := by
  have ne (i : Fin 3) : z ≠ G.site x i := by
    intro he
    rcases third d i with h | h | h
    · exact hz (he.trans (congrArg _ h))
    · rw [he, h] at ho
      exact ho.ne' (side_zero (left_mem_segment ℝ _ _))
    · rw [he, h] at ho
      exact ho.ne' (side_zero (right_mem_segment ℝ _ _))
  have op (i : Fin 3) (h : area (G.site x i) (G.site x (i+1)) z = 0) :
      z ∈ openSegment ℝ (G.site x i) (G.site x (i+1)) := by
    have hseg := G.side_of_zero hx h
    rw [← insert_endpoints_openSegment] at hseg
    rcases hseg with he | he | he
    · exact (ne i he).elim
    · exact (ne (i+1) he).elim
    · exact he
  have hc := G.in_cone d hx
  rcases hc.2.eq_or_lt with he | ht
  · exact ⟨d, ⟨G.corner_mem _ _, left_mem_segment ℝ _ _⟩, op d he.symm⟩
  · have he := hc.1.eq_or_lt.resolve_right (fun h => hn ⟨h, ht⟩)
    have eq : d+2+1 = d := by fin_cases d <;> rfl
    refine ⟨d+2, ⟨G.corner_mem _ _, ?_⟩, op (d+2) ?_⟩
    · rw [eq, G.corner_pos]
      exact right_mem_segment ℝ _ _
    · rw [eq]
      exact he.symm

private theorem cone_overlap (hs : G.Simple) (hp : G.bankPairs) (hu : G.inside u)
    (fan : G.diskFan u) (hd : G.corner x d = u) (he : G.corner y e = u)
    (ho : 0 < area (G.site x (d+1)) (G.site x (d+2)) z)
    (hx : z ∈ G.triangle x) (hy : z ∈ G.triangle y) :
    z ∈ G.sheets.p '' (G.seams.part x ∩ G.seams.part y) := by
  have same (h : x = y) : z ∈ G.sheets.p '' (G.seams.part x ∩ G.seams.part y) := by
    rwa [← h, inter_self, G.tile_image]
  by_cases hz : z = G.site x d
  · refine ⟨u, ⟨hd ▸ G.corner_mem x d, he ▸ G.corner_mem y e⟩, ?_⟩
    rw [← hd]
    exact hz.symm
  have hw := G.in_cone e hy
  by_cases h : G.openCone x d z
  · exact same (G.open_closed_eq fan hd he h hw)
  obtain ⟨i, hside, hseg⟩ := G.radial_contact hx hz ho h
  rw [hd] at hside
  rcases G.side_contact hs hp hu fan hside he hseg hw with eq | ⟨f, m⟩
  · exact same eq
  · exact G.glued m (openSegment_subset_segment ℝ _ _ hseg)

private theorem opposite_strict (u : G.Point) : ∀ᶠ z in 𝓝 (G.seams.pos u),
    ∀ x d, G.corner x d = u → 0 < area (G.site x (d+1)) (G.site x (d+2)) z := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun d => ?_
  by_cases h : G.corner x d = u
  · subst u
    have ht := G.cyclic x d
    rw [cycle] at ht
    rw [G.corner_pos]
    filter_upwards [Tendsto.eventually_lt tendsto_const_nhds
      (area_continuous _ _).continuousAt ht] with z hz
    exact fun _ => hz
  · exact Eventually.of_forall fun _ he => (h he).elim

/-- The angular fan and the actual dart matchings give a full disk tiling. -/
theorem cone_tiling (hs : G.Simple) (hp : G.bankPairs) {u : G.Point}
    (hu : G.inside u) (fan : G.diskFan u) : Nonempty (G.sheets.Tiling u Set.univ) := by
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp (G.opposite_strict u)
  have near (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      dist (G.seams.pos u + w) (G.seams.pos u) < r := by
    rwa [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
  refine ⟨⟨r, hr, mem_univ _, ?_, ?_, fun _ _ _ _ _ _ => mem_univ _⟩⟩
  · intro w hw
    obtain ⟨x, d, hd, hc⟩ := fan.1 (G.seams.pos u + w)
    refine ⟨_, mem_range_self x, hd ▸ G.corner_mem x d, ?_⟩
    rw [G.tile_image]
    exact angle_triangle (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_range_self d))
      (subset_convexHull ℝ _ (mem_range_self (d+1)))
      (subset_convexHull ℝ _ (mem_range_self (d+2))) (hl (near w hw.1) x d hd) hc
  · rintro w hw _ ⟨x, rfl⟩ hx _ ⟨y, rfl⟩ hy ht hv
    obtain ⟨d, hd⟩ := G.through_corner fan hx
    obtain ⟨e, he⟩ := G.through_corner fan hy
    rw [G.tile_image] at ht hv
    exact G.cone_overlap hs hp hu fan hd he (hl (near w hw.1) x d hd) ht hv

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.cone_tiling
