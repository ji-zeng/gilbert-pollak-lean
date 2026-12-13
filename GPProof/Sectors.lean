module

public import GPProof.Trace

/-!
# Cone tilings, links and boundary sectors
-/

@[expose] public section

/-! ## ThreeAngles -/
section
/-!
The three closed sectors of a balanced fork cover the plane.
Their open interiors are disjoint, and the two edges of each sector
give the corresponding weak half-plane inequalities for the unit rays.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

private theorem wedge_ray (x y z : ℂ) :
    wedge (ray x y) (z-x) = (dist x y)⁻¹ * area x y z := by
  rw [ray, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
  simp only [area, wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem area_ray {x y z : ℂ} (h : 0 ≤ area x y z) :
    0 ≤ wedge (ray x y) (z-x) := by
  rw [wedge_ray]
  exact mul_nonneg (inv_nonneg.mpr dist_nonneg) h

theorem area_ray_rev {x y z : ℂ} (h : 0 ≤ area x y z) :
    wedge (ray y x) (z-y) ≤ 0 := by
  rw [wedge_ray, reverse y x z]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr dist_nonneg) (neg_nonpos.mpr h)

theorem triangle_halves {a b c z : ℂ} (h : ClosedAngle c b a z) :
    wedge (ray a b) (z-a) ≤ 0 ∧ wedge (ray b c) (z-b) ≤ 0 :=
  ⟨area_ray_rev h.2, area_ray_rev h.1⟩

theorem disjoint_angles {a b c d z : ℂ} (h : InAngle c b a z) (g : InAngle d b c z) :
    False := by
  have hc := h.1
  rw [reverse c b z, neg_pos] at hc
  exact (not_lt_of_ge g.2.le) hc

private theorem angle_of_signs {x y b z : ℂ} (hx : x ≠ b) (hy : y ≠ b)
    (u : wedge (ray b x) (z-b) ≤ 0) (v : 0 ≤ wedge (ray b y) (z-b)) :
    ClosedAngle x b y z := by
  rw [wedge_ray] at u v
  rw [ClosedAngle, reverse x b z, neg_nonneg]
  exact ⟨nonpos_of_mul_nonpos_right u (inv_pos.mpr (dist_pos.mpr hx.symm)),
    nonneg_of_mul_nonneg_right v (inv_pos.mpr (dist_pos.mpr hy.symm))⟩

/-- The signed transverse components sum to zero. Somewhere around
the cycle a nonnegative component is followed by a nonpositive one. -/
theorem three_angles {a b c d : ℂ} (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b)
    (bal : ray b a + ray b c + ray b d = 0) :
    ∀ z, ClosedAngle c b a z ∨ ClosedAngle d b c z ∨ ClosedAngle a b d z := by
  intro z
  have sum : wedge (ray b a) (z-b) + wedge (ray b c) (z-b) + wedge (ray b d) (z-b) = 0 := by
    calc
      _ = wedge (ray b a + ray b c + ray b d) (z-b) := by
        simp only [wedge, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by rw [bal]; simp [wedge]
  rcases le_total 0 (wedge (ray b a) (z-b)) with u | u
  · rcases le_total (wedge (ray b c) (z-b)) 0 with v | v
    · exact Or.inl (angle_of_signs hc ha v u)
    · exact Or.inr (Or.inl (angle_of_signs hd hc (by linarith only [sum, u, v]) v))
  · rcases le_total 0 (wedge (ray b d) (z-b)) with w | w
    · exact Or.inr (Or.inr (angle_of_signs ha hd u w))
    · exact Or.inr (Or.inl (angle_of_signs hd hc w (by linarith only [sum, u, w])))

end GilbertPollak.Plane.Gap
end
end

/-! ## ConeDef -/
section
/-! The two tangent cones at each triangular corner and the complete fan condition. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

def closedCone (x : G.Index) (d : Fin 3) (z : ℂ) : Prop :=
  Gap.ClosedAngle (G.site x (d+2)) (G.site x d) (G.site x (d+1)) z

def openCone (x : G.Index) (d : Fin 3) (z : ℂ) : Prop :=
  Gap.InAngle (G.site x (d+2)) (G.site x d) (G.site x (d+1)) z

def diskFan (u : G.Point) : Prop :=
  (∀ z : ℂ, ∃ (x : G.Index) (d : Fin 3), G.corner x d = u ∧ G.closedCone x d z) ∧
  (∀ (x y : G.Index) (d e : Fin 3), G.corner x d = u → G.corner y e = u →
    ∀ z, G.openCone x d z → G.openCone y e z → x = y)

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshCone -/
section
/-!
The fan of numbered triangles at an internal vertex of a bank.
The comparison uses list positions throughout, so coincident developed
coordinates elsewhere in the cap do not create extra incidences.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap
open scoped Classical
variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}

/-- In a split fan the strict determinant inequalities on either
side of the cut imply the strict inequalities for the whole angle. -/
private theorem fan_inside {a b c : ℂ} {F : List (ℂ × ℂ × ℂ)} (h : Fan a b c F) :
    ∀ q ∈ F, ∀ x, InAngle q.1 q.2.1 q.2.2 x → InAngle a b c x := by
  induction h with
  | whole _ =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact fun _ hx => hx
  | @cut a b c z F turn inside _ ih =>
    intro q hq x hx
    have det : area a b x * area b c z =
        area a b z * area b c x + area a b c * area z b x := by
      simp only [area,wedge,Complex.sub_re,Complex.sub_im]
      ring
    rcases List.mem_cons.mp hq with rfl | hm
    · have h₁ : 0 < area a b x := hx.1
      have h₂ : 0 < area b z x := hx.2
      rw [Gap.reverse z b x,mul_neg,← sub_eq_add_neg] at det
      refine ⟨h₁,pos_of_mul_pos_right ?_ inside.1.le⟩
      rw [sub_eq_iff_eq_add.mp det.symm]
      exact add_pos (mul_pos h₁ inside.2) (mul_pos turn h₂)
    · obtain ⟨hz,hc⟩ := ih q hm x hx
      refine ⟨pos_of_mul_pos_left ?_ inside.2.le,hc⟩
      rw [det]
      exact add_pos (mul_pos inside.1 hc) (mul_pos turn hz)

private def selectSlot (p : ℕ → ℂ) (k : ℕ) (f : Face) : Option (ℂ × ℂ × ℂ) :=
  if k = f.1 then some (p f.2.2,p f.1,p f.2.1)
  else if k = f.2.1 then some (p f.1,p f.2.1,p f.2.2)
  else if k = f.2.2 then some (p f.2.1,p f.2.2,p f.1)
  else none

private theorem star_as_filter (p : ℕ → ℂ) (k : ℕ) (F : List Face) :
    Gap.star p k F = F.filterMap (selectSlot p k) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    rw [Gap.star,List.filterMap_cons,ih]
    simp only [selectSlot]
    split_ifs <;> rfl

variable (G : Plans R S)

private def angleTriple (x : G.Index) (d : Fin 3) : ℂ × ℂ × ℂ :=
  (G.site x (d+2),G.site x d,G.site x (d+1))

private theorem select_iff (x : G.Index) (k : ℕ) (q : ℂ × ℂ × ℂ) :
    selectSlot (G x.1).pos k (G.face x) = some q ↔
      ∃ d, G.slot x d = k ∧ G.angleTriple x d = q := by
  obtain ⟨_,h₁,h₂,_⟩ := (G x.1).triangles (G.face x) (List.get_mem _ x.2)
  constructor
  · unfold selectSlot
    split
    · next hk => exact fun h => ⟨0,hk.symm,Option.some.inj h⟩
    split
    · next hk => exact fun h => ⟨1,hk.symm,Option.some.inj h⟩
    split
    · next hk => exact fun h => ⟨2,hk.symm,Option.some.inj h⟩
    · simp
  · rintro ⟨d,rfl,rfl⟩
    let f := G.face x
    let p := (G x.1).pos
    fin_cases d
    · change selectSlot p f.1 f = some (p f.2.2,p f.1,p f.2.1)
      rw [selectSlot,ite_eq_left rfl]
    · change selectSlot p f.2.1 f = some (p f.1,p f.2.1,p f.2.2)
      rw [selectSlot,ite_eq_right h₁.ne',ite_eq_left rfl]
    · change selectSlot p f.2.2 f = some (p f.2.1,p f.2.2,p f.1)
      rw [selectSlot,ite_eq_right (h₁.trans h₂).ne',ite_eq_right h₂.ne',ite_eq_left rfl]

variable (reg : G.Regular) {i : Fin (R.n + 1)} {k : ℕ} {u : G.Point}

include reg in
private theorem select_corner (hu : G.Slot i k u) (j : Fin (G i).faces.length) (d : Fin 3)
    (hc : G.corner ⟨i,j⟩ d = u) :
    selectSlot (G i).pos k ((G i).faces.get j) = some (G.angleTriple ⟨i,j⟩ d) := by
  apply (G.select_iff ⟨i,j⟩ k _).mpr
  exact ⟨d,reg.unique ⟨⟨i,j⟩,d,rfl,rfl,hc⟩ hu,rfl⟩

include reg in
private theorem sectors_of_slot (hu : G.Slot i k u) (q : ℂ × ℂ × ℂ) :
    q ∈ Gap.star (G i).pos k (G i).faces ↔
      ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.corner x d = u ∧ G.angleTriple x d = q := by
  rw [star_as_filter,List.mem_filterMap]
  constructor
  · rintro ⟨f,hf,hq⟩
    obtain ⟨j,rfl⟩ := List.get_of_mem hf
    obtain ⟨d,hd,he⟩ := (G.select_iff ⟨i,j⟩ k q).mp hq
    exact ⟨⟨i,j⟩,d,rfl,reg.agree ⟨⟨i,j⟩,d,rfl,hd,rfl⟩ hu,he⟩
  · rintro ⟨⟨i',j⟩,d,hi,hc,rfl⟩
    change i' = i at hi
    subst i'
    exact ⟨_,List.get_mem _ j,G.select_corner reg hu j d hc⟩

variable {a b c : ℂ} {M : List ℂ}

include reg in
theorem fan_at_slot (hk : k < (G i).C.inner.length) (hu : G.Slot i k u)
    (slot : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k = a::b::c::M) :
    (∀ z, ClosedAngle a b c z ↔ ∃ (x : G.Index) (d : Fin 3),
      x.1 = i ∧ G.corner x d = u ∧ G.closedCone x d z) ∧
    (∀ (x y : G.Index) (d e : Fin 3), x.1 = i → y.1 = i →
      G.corner x d = u → G.corner y e = u → ∀ z, G.openCone x d z → G.openCone y e z →
      x = y) := by
  have fan := (G i).bank_fan k hk slot
  constructor
  · intro z
    rw [fan.covers]
    constructor
    · rintro ⟨q,hq,hz⟩
      obtain ⟨x,d,hi,hc,rfl⟩ := (G.sectors_of_slot reg hu q).mp hq
      exact ⟨x,d,hi,hc,hz⟩
    · rintro ⟨x,d,hi,hc,hz⟩
      exact ⟨G.angleTriple x d,(G.sectors_of_slot reg hu _).mpr ⟨x,d,hi,hc,rfl⟩,hz⟩
  · rintro ⟨i₁,j⟩ ⟨i₂,m⟩ d e h₁ h₂ hc hc' z hz hz'
    change i₁ = i at h₁
    change i₂ = i at h₂
    subst i₁
    subst i₂
    have dis := fan.disjoint
    rw [star_as_filter,List.pairwise_filterMap,List.pairwise_iff_get] at dis
    have hj := G.select_corner reg hu j d hc
    have hm := G.select_corner reg hu m e hc'
    rcases lt_trichotomy j m with hlt | he | hlt
    · exact (dis j m hlt _ hj _ hm z hz hz').elim
    · rw [he]
    · exact (dis m j hlt _ hm _ hj z hz' hz).elim

include reg in
theorem open_at_slot (hk : k < (G i).C.inner.length) (hu : G.Slot i k u)
    (slot : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k = a::b::c::M) :
    ∀ (x : G.Index) (d : Fin 3), x.1 = i → G.corner x d = u →
      ∀ z, G.openCone x d z → InAngle a b c z := by
  intro x d hi hc z hz
  exact fan_inside ((G i).bank_fan k hk slot) (G.angleTriple x d)
    ((G.sectors_of_slot reg hu _).mpr ⟨x,d,hi,hc,rfl⟩) z hz

end GilbertPollak.Plane.Plans
end
end

/-! ## ConeTiling -/
section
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
end
end

/-! ## MeshStack -/
section
/-!
Assemble a gap from its ear decomposition, in the subtype left after
removing all exterior sides. At a joining step the deleted vertex is
absent from the remaining interval of slots. Consequently the entire
overlap is precisely the retained part of one diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

private def centerOf (a b c : ℂ) : ℂ :=
  (1/3 : ℝ) • a + (2/3 : ℝ) • ((1/2 : ℝ) • b + (1/2 : ℝ) • c)

private theorem center_pos {p q r : ℂ} (ht : 0 < area p q r) :
    0 < area p q (centerOf p q r) ∧ 0 < area q r (centerOf p q r) ∧
      0 < area r p (centerOf p q r) := by
  have pos := mul_pos (show (0:ℝ) < 1/3 by norm_num) ht
  simp only [centerOf,area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] at pos ⊢
  exact ⟨by convert pos using 1; ring, by convert pos using 1; ring, by convert pos using 1; ring⟩

private theorem center_inside (x : G.Index) : ∃ u ∈ G.seams.part x, G.inside u := by
  have cv : Convex ℝ (G.triangle x) := convex_convexHull ℝ _
  have point (d : Fin 3) : G.site x d ∈ G.triangle x :=
    subset_convexHull ℝ _ (mem_range_self d)
  have mid := cv (point 1) (point 2) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have cen : centerOf (G.site x 0) (G.site x 1) (G.site x 2) ∈ G.triangle x :=
    cv (point 0) mid (by norm_num) (by norm_num) (by norm_num)
  rw [← G.tile_image] at cen
  obtain ⟨u,hu,he⟩ := cen
  refine ⟨u,hu,(G.strict_inside hu ?_).1⟩
  intro d
  have hc := center_pos (G.positive x)
  change G.seams.pos u = _ at he
  rw [he]
  fin_cases d
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

private theorem at_vertex {p q r z : ℂ} (ht : 0 < area p q r)
    (hp : area p q z = 0) (hr : area r p z = 0) : z = p := by
  have hc := coords p q r z
  have hq : 0 < area q r z := by linarith only [ht,hp,hr,Gap.split p q r z]
  simp only [hp,hr,zero_smul,add_zero] at hc
  exact (smul_right_injective ℂ hq.ne' hc).symm

private theorem area_affine (a b p q : ℂ) {s t : ℝ} (h : s+t = 1) :
    area a b (s • p + t • q) = s * area a b p + t * area a b q := by
  rw [show t = 1-s by linarith]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- Every supporting line through a convex combination contains each
endpoint of positive weight. At a corner two such lines fix the point. -/
private theorem mix_inside {x : G.Index} {u v w : G.Point}
    (hu : u ∈ G.seams.part x) (hv : v ∈ G.seams.part x) (hw : w ∈ G.seams.part x)
    (hi : G.inside u) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (h : s+t = 1)
    (eq : G.seams.pos w = s • G.seams.pos u + t • G.seams.pos v) : G.inside w := by
  have zero (d : Fin 3) (hz : area (G.site x d) (G.site x (d+1)) (G.seams.pos w) = 0) :
      area (G.site x d) (G.site x (d+1)) (G.seams.pos u) = 0 := by
    rw [eq,area_affine _ _ _ _ h] at hz
    rcases (G.side_support x d (G.tri_mem hu)).eq_or_lt with he|ha
    · exact he.symm
    · exact ((add_pos_of_pos_of_nonneg (mul_pos hs ha)
        (mul_nonneg ht (G.side_support x d (G.tri_mem hv)))).ne' hz).elim
  rintro ⟨y,e,ho,hy,hz⟩
  have corner (f : Fin 3) (he : G.seams.pos w = G.site y f) : False := by
    have eqw : G.corner y f = w := G.seams.injective y (G.corner_mem _ _) hy he.symm
    obtain ⟨d,hd⟩ := G.corner_transport (show G.corner y f ∈ G.seams.part x by rwa [eqw])
    have hw' : G.seams.pos w = G.site x d := congrArg G.seams.pos (hd.trans eqw).symm
    have h₁ := zero d (by rw [hw']; simp [area,wedge])
    have h₂ := zero (d+2) (by
      rw [hw',show d+2+1 = d by fin_cases d <;> rfl]
      exact side_zero (right_mem_segment ℝ _ _))
    rw [show d+2+1 = d by fin_cases d <;> rfl] at h₂
    have huw := G.seams.injective x hu hw ((at_vertex (G.cyclic x d) h₁ h₂).trans hw'.symm)
    exact hi ⟨y,e,ho,by rwa [huw],by rwa [huw]⟩
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with he|he|he
  · exact corner _ he
  · exact corner _ he
  · have xy := G.exposed_single ho hy he hw
    subst y
    have hzero := zero e (side_zero (openSegment_subset_segment ℝ _ _ he))
    exact hi ⟨x,e,ho,hu,G.side_of_zero (G.tri_mem hu) hzero⟩

theorem tile_inside (x : G.Index) :
    (Subtype.val ⁻¹' G.seams.part x : Set {u | G.inside u}).Nonempty ∧
    Convex ℝ ((fun u : {u | G.inside u} => G.sheets.p u) '' (Subtype.val ⁻¹' G.seams.part x)) := by
  obtain ⟨u,hu,hi⟩ := G.center_inside x
  refine ⟨⟨⟨u,hi⟩,hu⟩,?_⟩
  intro p hp q hq s t hs ht h
  rcases hs.eq_or_lt with h0|hs
  · rw [← h0,zero_smul,zero_add,show t = 1 by linarith,one_smul]
    exact hq
  obtain ⟨v,hv,rfl⟩ := hp
  obtain ⟨w,hw,rfl⟩ := hq
  have cv : Convex ℝ (G.sheets.p '' G.seams.part x) :=
    G.sheets.convex _ (mem_range_self x)
  obtain ⟨z,hz,he⟩ := cv (mem_image_of_mem G.sheets.p (show v.val ∈ G.seams.part x from hv))
    (mem_image_of_mem G.sheets.p (show w.val ∈ G.seams.part x from hw)) hs.le ht h
  exact ⟨⟨z,G.mix_inside hv hw hz v.property hs ht h he⟩,hz,he⟩

private def trimmed (x : G.Index) : Set {u | G.inside u} :=
  Subtype.val ⁻¹' G.seams.part x

private def group (k : Fin (R.n+1)) (F : List Face) : Set {u | G.inside u} :=
  {u | ∃ x : G.Index, x.1 = k ∧ G.face x ∈ F ∧ u.val ∈ G.seams.part x}

private structure StackRules : Prop where
  reg : G.Regular
  tile : ∀ x : G.Index, (G.trimmed x).Nonempty ∧
    Convex ℝ ((fun u : {u | G.inside u} => G.sheets.p u) '' G.trimmed x)
  contact : ∀ {x y : G.Index} {u : G.Point}, x ≠ y →
    u ∈ G.seams.part x → u ∈ G.seams.part y →
    (∃ d e, G.corner x d = u ∧ G.corner y e = u) ∨
    ∃ d e, G.OpenSide x d u ∧ G.Match x y d e
  interior : ∀ {x : G.Index} {d : Fin 3} {u : G.Point},
    ¬ G.outside x d → G.OpenSide x d u → G.inside u

variable {k : Fin (R.n+1)} {F : List Face} {q : Face} {i j : ℕ}

private theorem pick_face (hq : q ∈ (G k).faces) :
    ∃ x : G.Index, x.1 = k ∧ G.face x = q := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hq
  exact ⟨⟨k,n⟩, rfl, hn⟩

private theorem group_cons {x : G.Index} (hk : x.1 = k) (hq : G.face x = q) :
    G.group k (q::F) = G.trimmed x ∪ G.group k F := by
  ext u
  constructor
  · rintro ⟨y,hy,hm,hu⟩
    rcases List.mem_cons.mp hm with he|hf
    · have eq := he.trans hq.symm
      have hxy : y = x := G.same_index (d := 0) (e := 0) (hy.trans hk.symm)
        (congrArg Prod.fst eq) (congrArg (fun z : Face => z.2.1) eq)
      subst y
      exact .inl hu
    · exact .inr ⟨y,hy,hf,hu⟩
  · rintro (hu|⟨y,hy,hf,hu⟩)
    · exact ⟨x,hk,List.mem_cons.mpr (.inl hq),hu⟩
    · exact ⟨y,hy,List.mem_cons.mpr (.inr hf),hu⟩

private theorem slot_bounds {p : ℕ → ℂ} (h : Ears p i j F)
    {x : G.Index} (hx : G.face x ∈ F) (e : Fin 3) : i ≤ G.slot x e ∧ G.slot x e ≤ j := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.faces _ hx
  unfold slot
  split_ifs <;> omega

private theorem ear_base {p : ℕ → ℂ} (h : Ears p i j F) :
    ∃ q ∈ F, q.1 = i ∧ q.2.2 = j := by
  cases h <;> exact ⟨_,List.mem_cons_self,rfl,rfl⟩

private theorem match_base {x : G.Index} {d : Fin 3} (hk : x.1 = k)
    (hd : G.slot x d = i) (hd' : G.slot x (d+1) = j) (h : Ears (G k).pos i j F)
    (sub : ∀ q ∈ F, q ∈ (G k).faces) :
    ∃ y : G.Index, y.1 = k ∧ G.face y ∈ F ∧ G.Match x y d 2 := by
  obtain ⟨q,hq,h₁,h₂⟩ := ear_base h
  obtain ⟨y,hy,he⟩ := G.pick_face (sub q hq)
  have eq := hk.trans hy.symm
  have left : G.slot x d = G.slot y (2+1) := by
    change G.slot x d = (G.face y).1
    rw [he,h₁,hd]
  have right : G.slot x (d+1) = G.slot y 2 := by
    change G.slot x (d+1) = (G.face y).2.2
    rw [he,h₂,hd']
  refine ⟨y,hy,by rwa [he],?_,?_,.inl ⟨eq,left,right⟩⟩
  · unfold site
    rw [eq,left]
  · unfold site
    rw [eq,right]

/-- A vertex contact must be one of the two retained slots. At an
open contact both slots must be retained, fixing the whole side. -/
private theorem retained (rules : G.StackRules) {x y : G.Index} {d : Fin 3}
    {u : G.Point} (eq : x.1 = y.1)
    (gone : ∀ e, G.slot x (d+2) ≠ G.slot y e)
    (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    G.seams.pos u ∈ segment ℝ (G.site x d) (G.site x (d+1)) := by
  have ne : x ≠ y := by
    rintro rfl
    exact gone _ rfl
  rcases rules.contact ne hx hy with ⟨f,e,hf,he⟩ | ⟨f,e,ho,hm⟩
  · have hs : G.slot x f = G.slot y e := rules.reg.unique
      (G.at_slot x f) (show G.Slot x.1 (G.slot y e) (G.corner x f) from
        ⟨y,e,eq.symm,rfl,he.trans hf.symm⟩)
    have tri : ∀ d f : Fin 3, f = d ∨ f = d+1 ∨ f = d+2 := by decide
    rw [← hf,G.corner_pos]
    rcases tri d f with rfl|rfl|rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
    · exact (gone e hs).elim
  · obtain ⟨_,h₁,h₂⟩ := hm.2.2.resolve_right (fun k => k.1 eq)
    have tri : ∀ d f : Fin 3, f = d ∨ f = d+2 ∨ f+1 = d+2 := by decide
    rcases tri d f with he|he|he
    · subst f
      exact openSegment_subset_segment ℝ _ _ ho.2
    · exact (gone _ (he ▸ h₁)).elim
    · exact (gone _ (by rw [← he]; exact h₂)).elim

private theorem join_ear (rules : G.StackRules) {x : G.Index} (d : Fin 3)
    (hk : x.1 = k) (hq : G.face x = q)
    (hd : G.slot x d = i) (hd' : G.slot x (d+1) = j)
    (gone : G.slot x (d+2) < i ∨ j < G.slot x (d+2))
    (h : Ears (G k).pos i j F) (sub : ∀ q ∈ F, q ∈ (G k).faces)
    (tail : G.sheets.Stack G.inside (G.group k F)) :
    G.sheets.Stack G.inside (G.group k (q::F)) := by
  rw [G.group_cons hk hq]
  obtain ⟨y,hy,hy',m⟩ := G.match_base hk hd hd' h sub
  obtain ⟨ne,cv⟩ := rules.tile x
  refine .join (.tile (mem_range_self x) ne cv) tail
    ⟨_,mem_range_self x,fun _ hu => hu.1⟩ ?_ ?_
  · have hz := midpoint_mem_openSegment (𝕜 := ℝ) (G.site x d) (G.site x (d+1))
    obtain ⟨u,⟨hu,hv⟩,he⟩ := G.glued m (openSegment_subset_segment ℝ _ _ hz)
    have ho : G.OpenSide x d u := ⟨hu, by rwa [he]⟩
    have hi := rules.interior (fun out => G.outside_free out y 2 m) ho
    exact ⟨⟨u,hi⟩,hu,y,hy,hy',hv⟩
  · let f := fun u : {u | G.inside u} => G.sheets.p u
    have he : f '' (G.trimmed x ∩ G.group k F) =
        f '' G.trimmed x ∩ segment ℝ (G.site x d) (G.site x (d+1)) := by
      ext z
      constructor
      · rintro ⟨u,⟨hu,w,hw,hw',hv⟩,rfl⟩
        refine ⟨⟨u,hu,rfl⟩,G.retained rules (hk.trans hw.symm) ?_ hu hv⟩
        intro e
        have := G.slot_bounds h hw' e
        omega
      · rintro ⟨⟨u,hu,rfl⟩,hz⟩
        exact ⟨u,⟨hu,y,hy,hy',G.matched_mem m ⟨hu,hz⟩⟩,rfl⟩
    exact he.symm ▸ cv.inter (convex_segment _ _)

private theorem stack_ears (rules : G.StackRules) (h : Ears (G k).pos i j F)
    (sub : ∀ q ∈ F, q ∈ (G k).faces) :
    G.sheets.Stack G.inside (G.group k F) := by
  induction h with
  | triangle i _ =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have empty : G.group k [] = ∅ := by ext; simp [group]
    rw [G.group_cons hx hq,empty,union_empty]
    exact .tile (mem_range_self x) (rules.tile x).1 (rules.tile x).2
  | @low i j F _ rest ih =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have sb : ∀ q ∈ F, q ∈ (G k).faces := fun q hq => sub q (List.mem_cons_of_mem _ hq)
    refine G.join_ear rules 1 hx hq ?_ ?_ ?_ rest sb (ih sb)
    · change (G.face x).2.1 = _
      rw [hq]
    · change (G.face x).2.2 = _
      rw [hq]
    · left
      change (G.face x).1 < i+1
      rw [hq]
      exact Nat.lt_succ_self _
  | @high i j F _ rest ih =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have sb : ∀ q ∈ F, q ∈ (G k).faces := fun q hq => sub q (List.mem_cons_of_mem _ hq)
    refine G.join_ear rules 0 hx hq ?_ ?_ ?_ rest sb (ih sb)
    · change (G.face x).1 = _
      rw [hq]
    · change (G.face x).2.1 = _
      rw [hq]
    · right
      change j < (G.face x).2.2
      rw [hq]
      exact Nat.lt_succ_self _

private theorem stack_from_rules (rules : G.StackRules) (i : ℕ) (hi : i ≤ R.n) :
    G.sheets.Stack G.inside {u | G.gap i u.val} := by
  let k : Fin (R.n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have he : {u : {u | G.inside u} | G.gap i u.val} = G.group k (G k).faces := by
    ext u
    constructor
    · rintro ⟨x,hx,hu⟩
      have hk : x.1 = k := Fin.ext hx
      exact ⟨x,hk,by rw [← hk]; exact List.get_mem _ x.2,hu⟩
    · rintro ⟨x,hx,_,hu⟩
      exact ⟨x,congrArg Fin.val hx,hu⟩
  rw [he]
  exact G.stack_ears rules (G k).ears (fun _ h => h)

/-- The interior portion of every numbered gap is a stack of convex
tiles joined successively along nonempty convex portions of diagonals. -/
theorem stack (reg : G.Regular) (hs : G.Simple) (hp : G.bankPairs) (i : ℕ) (hi : i ≤ R.n) :
    G.sheets.Stack G.inside {u | G.gap i u.val} := by
  apply G.stack_from_rules _ i hi
  exact ⟨reg,G.tile_inside,fun ne hx hy => G.contact_cases hs hp ne hx hy,
    fun ho hu => G.open_inside hs hp ho hu⟩

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshBoundary -/
section
/-!
Boundary of the glued mesh. An exposed side is indexed by its starting
mark. Its label and position in the walk are read from the unique outgoing
exterior dart. Equal developed coordinates do not identify extra marks.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

/-- Boundary data together with the exact correspondence to exposed darts. -/
structure Rim where
  M : Finset G.Point
  boundary : ∀ i ∈ M, ¬ G.inside i
  terminal : ∀ i ∈ M, G.sheets.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, G.sheets.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, G.sheets.Edge (start w) (stop w)
  out : ∀ w z, z ∈ (side w).pts → ¬ G.inside z
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ G.inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, G.gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  side_spec : ∀ w, ∃ (x : G.Index) (d : Fin 3), G.outside x d ∧
    G.corner x d = (start w).val ∧ G.corner x (d+1) = (stop w).val ∧
    (side w).pts = {z | G.OpenSide x d z} ∧ label w = x.1.val
  covers : ∀ x d, G.outside x d → ∃ w, G.corner x d = (start w).val ∧
    G.corner x (d+1) = (stop w).val ∧ (side w).pts = {z | G.OpenSide x d z} ∧ label w = x.1.val
  marked : ∀ m : ↥M, ∃ i k, (G i).C.inner.length ≤ k ∧ k < (G i).last ∧ G.Slot i k m.val
  original_slot : ∀ i : Fin (R.n + 1), G.Slot i (G i).C.inner.length (original i.val).val

private theorem rim_first (i : Fin (R.n+1)) :
    (G i).pos (G i).C.inner.length = R.p i := by
  have he := (G i).C.stop
  rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at he
  have h := (G i).slots.2.2 _ _ he
  rwa [Nat.add_sub_cancel] at h

private theorem rim_room (i : Fin (R.n+1)) :
    (G i).C.inner.length < (G i).last := by
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (G i).C.nonempty)

private theorem rim_next (n i : ℕ) : Network.nextMark n i ≤ n := by
  unfold Network.nextMark
  split <;> omega

private theorem rim_dart_ne (x : G.Index) (d : Fin 3) : G.site x d ≠ G.site x (d+1) := by
  intro he
  have h := G.cyclic x d
  rw [he] at h
  simp [Gap.area, wedge] at h

private theorem rim_site_inj (x : G.Index) : Function.Injective (G.site x) := by
  intro d e h
  have h₀ : ∀ d e : Fin 3, d = e ∨ e = d+1 ∨ d = e+1 := by decide
  rcases h₀ d e with h' | rfl | rfl
  · exact h'
  · exact (G.rim_dart_ne _ _ h).elim
  · exact (G.rim_dart_ne _ _ h.symm).elim

/-- Construct the edge in its designated triangle. This specifies which
lift is used even if a segment occurs elsewhere in the development. -/
private theorem rim_edge (x : G.Index) (d : Fin 3) (z w : G.Point)
    (hz : G.corner x d = z) (hw : G.corner x (d+1) = w) :
    ∃ L : G.sheets.Edge z w, L.pts = {u | G.OpenSide x d u} := by
  subst z w
  have H (t : ℝ) : ∃ v ∈ G.seams.part x, t ∈ Set.Icc (0 : ℝ) 1 →
      G.seams.pos v = G.site x d + t • (G.site x (d+1) - G.site x d) := by
    by_cases h : t ∈ Set.Icc (0 : ℝ) 1
    · have h' : G.site x d + t • (G.site x (d+1) - G.site x d) ∈ G.triangle x := by
        apply G.side_sub x d
        rw [segment_eq_image']
        exact ⟨t,h,rfl⟩
      rw [← G.tile_image] at h'
      obtain ⟨u,hu,he⟩ := h'
      exact ⟨u,hu,fun _ => he⟩
    · exact ⟨_,G.corner_mem x d,fun ht => (h ht).elim⟩
  choose f hf he using H
  have h₀ : f 0 = G.corner x d := by
    apply G.seams.injective x (hf 0) (G.corner_mem _ _)
    rw [he 0 ⟨le_rfl,zero_le_one⟩,zero_smul,add_zero,G.corner_pos]
  have h₁ : f 1 = G.corner x (d+1) := by
    apply G.seams.injective x (hf 1) (G.corner_mem _ _)
    rw [he 1 ⟨zero_le_one,le_rfl⟩,one_smul,add_sub_cancel,G.corner_pos]
  refine ⟨⟨f,h₀,h₁,⟨_,Set.mem_range_self x,fun t _ => hf t⟩,he⟩,?_⟩
  ext u
  change u ∈ f '' Set.Ioo 0 1 ↔ G.OpenSide x d u
  rw [OpenSide,openSegment_eq_image']
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨hf t,t,ht,(he t (Set.Ioo_subset_Icc_self ht)).symm⟩
  · rintro ⟨hu,t,ht,he'⟩
    exact ⟨t,ht,G.seams.injective x (hf t) hu ((he t (Set.Ioo_subset_Icc_self ht)).trans he')⟩

private def rimMarks : Finset G.Point :=
  (univ.filter fun q : G.Index × Fin 3 => G.outside q.1 q.2).image fun q => G.corner q.1 q.2

private abbrev Mark := ↥G.rimMarks

private theorem rim_mem (u : G.Point) : u ∈ G.rimMarks ↔
    ∃ q : G.Index × Fin 3, G.outside q.1 q.2 ∧ G.corner q.1 q.2 = u := by
  simp only [rimMarks,mem_image,mem_filter,mem_univ,true_and]

private def rimDart (w : G.Mark) : G.Index × Fin 3 := ((G.rim_mem w).mp w.property).choose

private theorem rim_out (w : G.Mark) : G.outside (G.rimDart w).1 (G.rimDart w).2 :=
  ((G.rim_mem w).mp w.property).choose_spec.1

private theorem rim_start (w : G.Mark) : G.corner (G.rimDart w).1 (G.rimDart w).2 = w.val :=
  ((G.rim_mem w).mp w.property).choose_spec.2

private theorem rim_unmarked {x : G.Index} {d : Fin 3} (ho : G.outside x d)
    {z : G.Point} (hz : G.OpenSide x d z) : z ∉ G.rimMarks := by
  intro hm
  obtain ⟨⟨y,e⟩,_,he⟩ := (G.rim_mem z).mp hm
  change G.corner y e = z at he
  subst z
  have he := G.exposed_single ho hz.1 hz.2 (G.corner_mem y e)
  subst y
  have hw := hz.2
  rw [G.corner_pos] at hw
  have h₁ := G.side_index (e := e) hw (left_mem_segment ℝ _ _)
  have h₂ := G.side_index (e := e+2) hw (by
    rw [show e+2+1 = e from (by decide : ∀ i : Fin 3, i+2+1 = i) e]
    exact right_mem_segment ℝ _ _)
  exact (by decide : ∀ i : Fin 3, i+2 ≠ i) e (h₂.trans h₁.symm)

private def rimGap (w : G.Mark) : Fin (R.n + 1) := (G.rimDart w).1.1

private def rimKey (w : G.Mark) : ℕ := G.slot (G.rimDart w).1 (G.rimDart w).2

private theorem rim_limits (w : G.Mark) :
    (G (G.rimGap w)).C.inner.length ≤ G.rimKey w ∧ G.rimKey w < (G (G.rimGap w)).last := by
  have ho := G.rim_out w
  have hl := ho.2.2
  rw [ho.2.1] at hl
  exact ⟨ho.1,hl⟩

private theorem rim_slot (w : G.Mark) : G.Slot (G.rimGap w) (G.rimKey w) w.val :=
  ⟨_,_,rfl,rfl,G.rim_start w⟩

private theorem rim_exists (i : Fin (R.n+1)) (k : ℕ)
    (hk : (G i).C.inner.length ≤ k) (hl : k < (G i).last) :
    ∃ w : G.Mark, G.Slot i k w.val := by
  have hb : Gap.Border 0 (G i).last k (k+1) := .inl ⟨Nat.zero_le _,rfl,hl⟩
  obtain ⟨x,d,hx,he,hf⟩ := G.dart_exists i k (k+1) (((G i).incidence.2 _ _).mpr hb).1
  have ho : G.outside x d := by
    rw [outside,hx,he,hf]
    exact ⟨hk,rfl,hl⟩
  exact ⟨⟨G.corner x d,(G.rim_mem _).mpr ⟨(x,d),ho,rfl⟩⟩,x,d,hx,he,rfl⟩

private def rimOriginal (i : ℕ) : G.Mark :=
  let j : Fin (R.n+1) := ⟨min i R.n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  (G.rim_exists j _ le_rfl (G.rim_room j)).choose

private theorem rim_orig_slot (i : Fin (R.n+1)) :
    G.Slot i (G i).C.inner.length (G.rimOriginal i.val).val := by
  let j : Fin (R.n+1) := ⟨min i.val R.n,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have e : j = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have he := (G.rim_exists j _ le_rfl (G.rim_room j)).choose_spec
  change G.Slot j (G j).C.inner.length (G.rimOriginal i.val).val at he
  rwa [e] at he

private theorem rim_last (r : G.Regular) (i : Fin (R.n+1)) :
    G.Slot i (G i).last (G.rimOriginal (Network.nextMark R.n i)).val := by
  let j : Fin (R.n+1) := ⟨Network.nextMark R.n i, Nat.lt_succ_of_le (rim_next _ _)⟩
  obtain ⟨u,hu⟩ := r.exists_slot i (G i).last le_rfl
  have he := r.across hu (G.rim_orig_slot j) (.inl rfl) (.inr le_rfl)
    (show (G i).pos (G i).last = (G j).pos (G j).C.inner.length by
      rw [G.rim_first j]
      exact (G i).slots.first.1)
  rw [he] at hu
  exact hu

private theorem rim_in (r : G.Regular) {i : Fin (R.n+1)} {k : ℕ} {u : G.Point}
    (hs : G.Slot i k u) (hk : (G i).C.inner.length ≤ k) (hl : k ≤ (G i).last) :
    u ∈ G.rimMarks := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [r.agree hs (G.rim_last r i)]
    exact Subtype.property _
  · obtain ⟨w,hw⟩ := G.rim_exists i k hk hl
    rw [r.agree hs hw]
    exact w.property

private theorem rim_end_mem (r : G.Regular) {x : G.Index} {d : Fin 3} (ho : G.outside x d) :
    G.corner x (d+1) ∈ G.rimMarks :=
  G.rim_in r (G.at_slot _ _) (by rw [ho.2.1]; exact ho.1.trans (Nat.le_succ _)) ho.2.2

private def rimEnd (r : G.Regular) (w : G.Mark) : G.Mark :=
  ⟨G.corner (G.rimDart w).1 ((G.rimDart w).2+1),G.rim_end_mem r (G.rim_out w)⟩

private theorem rim_end_slot (r : G.Regular) (w : G.Mark) :
    G.Slot (G.rimGap w) (G.rimKey w + 1) (G.rimEnd r w).val :=
  ⟨_,_,rfl,(G.rim_out w).2.1,rfl⟩

/-- In the half-open numbering, only the first slot can belong to
another gap. Its developed position then determines the original label. -/
private theorem rim_key_eq (ha : a ∉ P) (r : G.Regular) {i : Fin (R.n+1)} {k : ℕ}
    (w : G.Mark) (hw : G.Slot i k w.val) (hk : (G i).C.inner.length ≤ k)
    (hl : k < (G i).last) : G.rimGap w = i ∧ G.rimKey w = k := by
  have hw' := G.rim_slot w
  by_cases he : G.rimGap w = i
  · rw [he] at hw'
    exact ⟨he,r.unique hw' hw⟩
  obtain ⟨h₁,h₂⟩ := G.rim_limits w
  have h₃ := r.separate he hw' hw
  have h₄ := r.separate (Ne.symm he) hw hw'
  unfold bankSlot at h₃ h₄
  have eq := (G.slot_pos hw').symm.trans (G.slot_pos hw)
  rw [show G.rimKey w = (G (G.rimGap w)).C.inner.length by omega,
    show k = (G i).C.inner.length by omega, G.rim_first, G.rim_first] at eq
  exact (he (Fin.ext (R.sites_distinct ha ⟨Nat.zero_le _,Nat.le_of_lt_succ (G.rimGap w).isLt⟩
    ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩ eq))).elim

private theorem rim_dart_eq (ha : a ∉ P) (r : G.Regular) {x : G.Index} {d : Fin 3}
    (ho : G.outside x d) (w : G.Mark) (hw : G.corner x d = w.val) : G.rimDart w = (x,d) := by
  obtain ⟨hi,hk⟩ := G.rim_key_eq ha r w (show G.Slot x.1 (G.slot x d) w.val from
    ⟨x,d,rfl,rfl,hw⟩) ho.1 (by have h := ho.2.2; rw [ho.2.1] at h; exact h)
  have hx : (G.rimDart w).1 = x :=
    G.same_index (d := (G.rimDart w).2) (e := d) hi hk
      ((G.rim_out w).2.1.trans ((congrArg (· + 1) hk).trans ho.2.1.symm))
  have he := (G.rim_start w).trans hw.symm
  rw [hx] at he
  exact Prod.ext hx (G.rim_site_inj x (congrArg G.seams.pos he))

/-- Reading a mark as an endpoint instead uses the opposite half-open
convention. The final slot is the first slot of the next label. -/
private theorem rim_end_inj (ha : a ∉ P) (r : G.Regular) :
    Function.Injective (G.rimEnd r) := by
  intro w v eq
  have hw := G.rim_end_slot r w
  have hv := G.rim_end_slot r v
  rw [eq] at hw
  by_cases hi : G.rimGap w = G.rimGap v
  · rw [hi] at hw
    have hk := Nat.succ.inj (r.unique hw hv)
    have hs := G.rim_slot w
    rw [hi,hk] at hs
    exact Subtype.ext (r.agree hs (G.rim_slot v))
  have hw' := (G.rim_limits w).1
  have hv' := (G.rim_limits v).1
  have h₁ := r.separate hi hw hv
  have h₂ := r.separate (Ne.symm hi) hv hw
  unfold bankSlot at h₁ h₂
  have h := (G.slot_pos hw).symm.trans (G.slot_pos hv)
  rw [show G.rimKey w + 1 = (G (G.rimGap w)).last by omega,
    show G.rimKey v + 1 = (G (G.rimGap v)).last by omega] at h
  have h₃ := (G (G.rimGap w)).slots.first.1.symm.trans
    (h.trans (G (G.rimGap v)).slots.first.1)
  have he := R.sites_distinct ha ⟨Nat.zero_le _,rim_next _ _⟩ ⟨Nat.zero_le _,rim_next _ _⟩ h₃
  apply (hi (Fin.ext ?_)).elim
  unfold Network.nextMark at he
  split_ifs at he <;> omega

private def rimStop (ha : a ∉ P) (r : G.Regular) : G.Mark ≃ G.Mark :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (G.rim_end_inj ha r))

private def rimRest (i : Fin (R.n + 1)) (k : ℕ) : Finset G.Mark :=
  univ.filter fun v => G.rimGap v = i ∧ k ≤ G.rimKey v

private theorem rim_rest_split [DecidableEq G.Mark] (r : G.Regular)
    {i : Fin (R.n+1)} {k : ℕ} (w : G.Mark)
    (hw : G.Slot i k w.val) (hi : G.rimGap w = i) (hk : G.rimKey w = k) :
    G.rimRest i k = insert w (G.rimRest i (k+1)) := by
  ext v
  simp only [rimRest,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨he,hv⟩
    rcases hv.eq_or_lt with h | h
    · left
      have hs := G.rim_slot v
      rw [he,← h] at hs
      exact Subtype.ext (r.agree hs hw)
    · exact .inr ⟨he,h⟩
  · rintro (rfl | ⟨he,h⟩)
    · exact ⟨hi,hk.ge⟩
    · exact ⟨he,Nat.le_of_lt h⟩

private theorem rim_walk_from [δ : DecidableEq G.Mark] (ha : a ∉ P) (r : G.Regular)
    (i : Fin (R.n+1))
    (k : ℕ) (hk : (G i).C.inner.length ≤ k) (hl : k ≤ (G i).last)
    (w : G.Mark) (hw : G.Slot i k w.val) :
    @Walk _ _ (Equiv.refl G.Mark) (G.rimStop ha r) δ
      w (G.rimOriginal (Network.nextMark R.n i)) (G.rimRest i k) := by
  rcases hl.eq_or_lt with he | hlt
  · subst k
    have hn : G.rimRest i (G i).last = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h,h'⟩ := (mem_filter.mp hv).2
      have h₀ := (G.rim_limits v).2
      rw [h] at h₀
      exact h₀.not_ge h'
    have ew : w = G.rimOriginal (Network.nextMark R.n i) :=
      Subtype.ext (r.agree hw (G.rim_last r i))
    rw [hn,ew]
    exact Walk.nil _
  · obtain ⟨hi,he⟩ := G.rim_key_eq ha r w hw hk hlt
    have hs := G.rim_end_slot r w
    rw [hi,he] at hs
    have rest := rim_walk_from ha r i (k+1) (hk.trans (Nat.le_succ _)) hlt (G.rimEnd r w) hs
    have fresh : w ∉ G.rimRest i (k+1) := by
      intro h
      have h' := (mem_filter.mp h).2.2
      omega
    rw [G.rim_rest_split r w hw hi he]
    exact Walk.step w rest fresh
termination_by (G i).last - k
decreasing_by omega

private theorem rim_walk (ha : a ∉ P) (r : G.Regular) (i : ℕ) (hi : i ≤ R.n) :
    @Walk _ _ (Equiv.refl G.Mark) (G.rimStop ha r) (fun u v => Classical.propDecidable (u = v))
      (G.rimOriginal i) (G.rimOriginal (Network.nextMark R.n i))
      (univ.filter fun w => i = (G.rimGap w).val) := by
  let _ : DecidableEq G.Mark := fun u v => Classical.propDecidable (u = v)
  let j : Fin (R.n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hr : G.rimRest j (G j).C.inner.length =
      univ.filter (fun w : G.Mark => i = (G.rimGap w).val) := by
    ext w
    simp only [rimRest,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h,_⟩
      exact (congrArg Fin.val h).symm
    · intro h
      have he : G.rimGap w = j := Fin.ext h.symm
      exact ⟨he,by rw [← he]; exact (G.rim_limits w).1⟩
  rw [← hr]
  exact G.rim_walk_from ha r j _ le_rfl (G.rim_room j).le _ (G.rim_orig_slot j)

private def rimSide (r : G.Regular) (w : G.Mark) :
    G.sheets.Edge w.val (G.rimEnd r w).val :=
  (G.rim_edge _ _ _ (G.rimEnd r w).val (G.rim_start w) rfl).choose

private theorem rim_side (r : G.Regular) (w : G.Mark) :
    (G.rimSide r w).pts = {z | G.OpenSide (G.rimDart w).1 (G.rimDart w).2 z} :=
  (G.rim_edge _ _ _ (G.rimEnd r w).val (G.rim_start w) rfl).choose_spec

private theorem rim_side_mem (r : G.Regular) (w : G.Mark) {z : G.Point}
    (hz : z ∈ (G.rimSide r w).pts) : G.OpenSide (G.rimDart w).1 (G.rimDart w).2 z := by
  rw [G.rim_side] at hz
  exact hz

private theorem rim_covers (ha : a ∉ P) (r : G.Regular) (x : G.Index) (d : Fin 3)
    (ho : G.outside x d) :
    ∃ w : G.Mark, G.corner x d = w.val ∧ G.corner x (d+1) = (G.rimEnd r w).val ∧
      (G.rimSide r w).pts = {z | G.OpenSide x d z} ∧ (G.rimGap w).val = x.1.val := by
  let w : G.Mark := ⟨G.corner x d,(G.rim_mem _).mpr ⟨(x,d),ho,rfl⟩⟩
  have he := G.rim_dart_eq ha r ho w rfl
  refine ⟨w,rfl,?_,?_,?_⟩
  · change G.corner x (d+1) = G.corner (G.rimDart w).1 ((G.rimDart w).2+1)
    rw [he]
  · rw [G.rim_side,he]
  · rw [rimGap,he]

private theorem rim_outer (ha : a ∉ P) (r : G.Regular) (z : G.Point)
    (hz : ¬ G.inside z) (hm : z ∉ G.rimMarks) : ∃ w, z ∈ (G.rimSide r w).pts := by
  obtain ⟨x,d,ho,hx,hseg⟩ := not_not.mp hz
  obtain ⟨w,_,_,he,_⟩ := G.rim_covers ha r x d ho
  refine ⟨w,?_⟩
  rw [he]
  refine ⟨hx,mem_openSegment_of_ne_left_right ?_ ?_ hseg⟩
  · intro hp
    have eq := G.seams.injective x (G.corner_mem x d) hx hp
    exact hm ((G.rim_mem z).mpr ⟨(x,d),ho,eq⟩)
  · intro hp
    have eq := G.seams.injective x (G.corner_mem x (d+1)) hx hp
    exact hm (eq ▸ G.rim_end_mem r ho)

/-- Every exposed arc follows the numbered slots from the original mark
to the next original mark. All intermediate marks are distinct occurrences. -/
def rim (ha : a ∉ P) (r : G.Regular) : G.Rim where
  M := G.rimMarks
  boundary := by
    intro u hu hi
    obtain ⟨⟨x,d⟩,ho,rfl⟩ := (G.rim_mem _).mp hu
    exact hi ⟨x,d,ho,G.corner_mem x d,left_mem_segment ℝ _ _⟩
  terminal := by
    intro u hu
    obtain ⟨⟨x,d⟩,ho,rfl⟩ := (G.rim_mem _).mp hu
    exact (G.outside_terminals ho).1
  original := G.rimOriginal
  sites i hi := by
    let j : Fin (R.n + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact (G.slot_pos (G.rim_orig_slot j)).trans (G.rim_first j)
  start := Equiv.refl _
  stop := G.rimStop ha r
  side := G.rimSide r
  out w z hz := by
    have hu := G.rim_side_mem r w hz
    exact fun hi => hi ⟨_,_,G.rim_out w,hu.1,openSegment_subset_segment ℝ _ _ hu.2⟩
  unmarked w z hz := G.rim_unmarked (G.rim_out w) (G.rim_side_mem r w hz)
  outer := G.rim_outer ha r
  label w := (G.rimGap w).val
  unique w z hz := by
    have hu := G.rim_side_mem r w hz
    exact G.exposed_label (G.rim_out w) hu.1 hu.2
  walk := G.rim_walk ha r
  side_spec w := ⟨_,_,G.rim_out w,G.rim_start w,rfl,G.rim_side r w,rfl⟩
  covers := G.rim_covers ha r
  marked m := ⟨_,_,(G.rim_limits m).1,(G.rim_limits m).2,G.rim_slot m⟩
  original_slot := G.rim_orig_slot

variable {G}

theorem Rim.label_spec (H : G.Rim) {w : ↥H.M} {x : G.Index} {d : Fin 3}
    (ho : G.outside x d) (he : G.corner x d = (H.start w).val) : H.label w = x.1.val := by
  obtain ⟨v,hv,_,_,hl⟩ := H.covers x d ho
  have hw : w = v := H.start.injective (Subtype.ext (he.symm.trans hv))
  rwa [hw]

theorem Rim.classify (H : G.Rim) (r : G.Regular) (m : ↥H.M) :
    (∃ i : Fin (R.n + 1), m = H.original i.val) ∨
    ∃ i k, (G i).C.inner.length < k ∧ k < (G i).last ∧ G.Slot i k m.val := by
  obtain ⟨i,k,hk,hl,hs⟩ := H.marked m
  rcases hk.eq_or_lt with rfl | hk
  · exact .inl ⟨i,Subtype.ext (r.agree hs (H.original_slot i))⟩
  · exact .inr ⟨i,k,hk,hl,hs⟩

end GilbertPollak.Plane.Plans
end
end

/-! ## SingleSector -/
section
/-! Radial coordinates in the sector at a triangle corner. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

structure SingleSector (G : Plans R S) (i : G.Index) (d : Fin 3) where
  r : ℝ
  pos : 0 < r
  u : ℝ → ℂ
  cont : ContinuousOn u (Icc 0 1)
  unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1
  turn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, t < w → 0 < wedge (u t) (u w)
  first : u 0 = ray (G.site i d) (G.site i (d+1))
  last : u 1 = ray (G.site i d) (G.site i (d+2))
  point : ∀ s ∈ Ioc 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
    let z := G.site i d + s • u t
    z ∈ G.triangle i ∧
    (t = 0 → z ∈ openSegment ℝ (G.site i d) (G.site i (d+1))) ∧
    (t = 1 → z ∈ openSegment ℝ (G.site i (d+2)) (G.site i d)) ∧
    (t ∈ Ioo (0 : ℝ) 1 → ∀ e, 0 < Gap.area (G.site i e) (G.site i (e+1)) z)
  cover : ∀ z ∈ G.triangle i, z ≠ G.site i d → dist z (G.site i d) < r →
    ∃ s ∈ Ioc 0 r, ∃ t ∈ Icc (0 : ℝ) 1, z = G.site i d + s • u t

open Gap

/-- Displacement from the corner to a point moving along the opposite side. -/
private def chord (x y z : ℂ) (t : ℝ) : ℂ :=
  (1-t) • (y-x) + t • (z-x)

private def radial (x y z : ℂ) (t : ℝ) : ℂ :=
  ‖chord x y z t‖⁻¹ • chord x y z t

private theorem chord_cont (x y z : ℂ) : Continuous (chord x y z) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private theorem chord_det (x y z : ℂ) (t w : ℝ) :
    wedge (chord x y z t) (chord x y z w) = (w-t) * area x y z := by
  simp only [chord,area,wedge,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem chord_pos {x y z : ℂ} (h : 0 < area x y z) (t : ℝ) :
    0 < ‖chord x y z t‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hw := chord_det x y z t (t+1)
  rw [he,add_sub_cancel_left,one_mul] at hw
  exact h.ne (by simpa [wedge] using hw)

private theorem radial_turn {x y z : ℂ} (h : 0 < area x y z) {t w : ℝ} (htw : t < w) :
    0 < wedge (radial x y z t) (radial x y z w) := by
  have hs (a b : ℂ) (u v : ℝ) : wedge (u • a) (v • b) = u * v * wedge a b := by
    simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [radial,radial,hs,chord_det]
  exact mul_pos (mul_pos (inv_pos.mpr (chord_pos h _)) (inv_pos.mpr (chord_pos h _)))
    (mul_pos (sub_pos.mpr htw) h)

private theorem radial_end (x y : ℂ) : ‖y-x‖⁻¹ • (y-x) = ray x y := by
  rw [ray,dist_comm,dist_eq_norm,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

/-- For radii smaller than the distance to the opposite side, the
radial point is a strict mixture of the corner and the side point. -/
private theorem radial_mem {x y z : ℂ} {U : Set ℂ} (cv : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (h : 0 < area x y z)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hsmall : s < ‖chord x y z t‖) :
    let p := x + s • radial x y z t
    p ∈ U ∧ (t = 0 → p ∈ openSegment ℝ x y) ∧ (t = 1 → p ∈ openSegment ℝ z x) ∧
      (t ∈ Ioo (0 : ℝ) 1 → 0 < area x y p ∧ 0 < area y z p ∧ 0 < area z x p) := by
  let k := s / ‖chord x y z t‖
  have hk : 0 < k := div_pos hs (chord_pos h t)
  have hl : 0 < 1-k := sub_pos.mpr ((div_lt_one (chord_pos h t)).mpr hsmall)
  have eq : x + s • radial x y z t =
      (1-k) • x + k • ((1-t) • y + t • z) := by
    rw [radial,smul_smul,← div_eq_mul_inv]
    change x + k • chord x y z t = _
    apply Complex.ext <;>
      simp only [chord,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  dsimp only
  rw [eq]
  refine ⟨cv hx (cv hy hz (sub_nonneg.mpr ht.2) ht.1 (by ring)) hl.le hk.le (by ring),
    ?_,?_,?_⟩
  · intro ht0
    refine ⟨1-k,k,hl,hk,by ring,?_⟩
    simp [ht0]
  · intro ht1
    refine ⟨k,1-k,hk,hl,by ring,?_⟩
    simp [ht1,add_comm]
  · intro hi
    let p := (1-k) • x + k • ((1-t) • y + t • z)
    have he : area x y p = k * t * area x y z ∧
        area y z p = (1-k) * area x y z ∧ area z x p = k * (1-t) * area x y z := by
      simp only [p,area,wedge,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul]
      exact ⟨by ring,by ring,by ring⟩
    change 0 < area x y p ∧ 0 < area y z p ∧ 0 < area z x p
    rw [he.1,he.2.1,he.2.2]
    exact ⟨mul_pos (mul_pos hk hi.1) h,mul_pos hl h,
      mul_pos (mul_pos hk (sub_pos.mpr hi.2)) h⟩

/-- The two supporting half planes give nonnegative coordinates. Their
ratio selects a point on the opposite side on the same ray. -/
private theorem radial_rep {x y z p : ℂ} (h : 0 < area x y z)
    (hy : 0 ≤ area z x p) (hz : 0 ≤ area x y p) (hne : p ≠ x) :
    ∃ t ∈ Icc (0 : ℝ) 1, p = x + dist p x • radial x y z t := by
  let m := area z x p
  let n := area x y p
  have he : m • (y-x) + n • (z-x) = area x y z • (p-x) := by
    apply Complex.ext <;>
      simp only [m,n,area,wedge,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hs : 0 < m+n := by
    change 0 ≤ m at hy
    change 0 ≤ n at hz
    by_contra! hle
    rw [show m = 0 by linarith,show n = 0 by linarith,zero_smul,zero_smul,zero_add] at he
    exact (smul_ne_zero h.ne' (sub_ne_zero.mpr hne)) he.symm
  let t := n/(m+n)
  have ht : 1-t = m/(m+n) := by
    unfold t
    rw [sub_eq_iff_eq_add,← add_div,div_self hs.ne']
  refine ⟨t,⟨div_nonneg hz hs.le,(div_le_one hs).mpr (le_add_of_nonneg_left hy)⟩,?_⟩
  let k := (m+n)⁻¹ * area x y z
  have hk : 0 < k := mul_pos (inv_pos.mpr hs) h
  have eq : chord x y z t = k • (p-x) := by
    rw [chord,ht]
    unfold t k
    rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,he,mul_smul]
  have hd : 0 < ‖p-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [dist_eq_norm,radial,eq,norm_smul,Real.norm_of_nonneg hk.le,smul_smul,smul_smul,
    show ‖p-x‖ * (k * ‖p-x‖)⁻¹ * k = 1 by field_simp,one_smul,add_sub_cancel]

theorem single_sector (G : Plans R S) (i : G.Index) (d : Fin 3) :
    Nonempty (G.SingleSector i d) := by
  let x := G.site i d
  let y := G.site i (d+1)
  let z := G.site i (d+2)
  have h : 0 < area x y z := G.cyclic i d
  have hc := chord_cont x y z
  obtain ⟨t₀,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0,left_mem_Icc.mpr zero_le_one⟩) hc.norm.continuousOn
  obtain ⟨r,hr,hr'⟩ := exists_between (chord_pos h t₀)
  refine ⟨⟨r,hr,radial x y z,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ((hc.norm.inv₀ (fun t => (chord_pos h t).ne')).smul hc).continuousOn
  · intro t _
    rw [radial,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (chord_pos h t).ne']
  · exact fun _ _ _ _ htw => radial_turn h htw
  · simpa [radial,chord,x,y] using radial_end x y
  · simpa [radial,chord,x,z] using radial_end x z
  · intro s hs t ht
    have hsmall : s < ‖chord x y z t‖ := (hs.2.trans_lt hr').trans_le (hmin ht)
    have mem (e : Fin 3) : G.site i e ∈ G.triangle i :=
      subset_convexHull ℝ _ (mem_range_self e)
    obtain ⟨hm,hf,hl,hi⟩ := radial_mem (G.pasting.convex i) (mem d) (mem (d+1))
      (mem (d+2)) h ht hs.1 hsmall
    refine ⟨hm,hf,hl,?_⟩
    intro ht' e
    have tr : ∀ i j : Fin 3, j = i ∨ (j = i+1 ∧ j+1 = i+2) ∨ (j = i+2 ∧ j+1 = i) := by
      decide
    rcases tr d e with h₀|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₀]; exact (hi ht').1
    · rw [h₂,h₁]; exact (hi ht').2.1
    · rw [h₂,h₁]; exact (hi ht').2.2
  · intro p hp hne hd
    have hv := G.side_support i (d+2) hp
    rw [show d+2+1 = d by fin_cases d <;> decide] at hv
    exact ⟨dist p x,⟨dist_pos.mpr hne,hd.le⟩,radial_rep h hv (G.side_support i d hp) hne⟩

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshLink -/
section
/-!
The ordered link at a boundary mark. Each incident triangle supplies a
sector. Concatenating the sectors in the order of the matched sides gives
an angular parameter in the surface, even if its development winds more
than once around the center.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans.OrderLink
open Set Filter
open scoped Classical Topology

/-- In the global parameter interval, corner number i occupies one
closed subinterval, with coordinate ranging from zero to one. -/
private def coord (n i : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * t - i

private def band (n i : ℕ) : Set ℝ := coord n i ⁻¹' Icc 0 1

private theorem coord_cont (n i : ℕ) : Continuous (coord n i) := by
  unfold coord
  fun_prop

private theorem band_closed (n i : ℕ) : IsClosed (band n i) :=
  isClosed_Icc.preimage (coord_cont n i)

private theorem coord_lt (n i : ℕ) {t w : ℝ} (htw : t < w) : coord n i t < coord n i w :=
  sub_lt_sub_right (mul_lt_mul_of_pos_left htw (by positivity : 0 < (n : ℝ) + 1)) _

private theorem cover_bands (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i ≤ n, t ∈ band n i := by
  have aux (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hm : s ≤ (m : ℝ) + 1) :
      ∃ i ≤ m, s - i ∈ Icc (0 : ℝ) 1 := by
    induction m with
    | zero => exact ⟨0, le_rfl, by simpa using hs, by simpa using hm⟩
    | succ m ih =>
      by_cases h : s ≤ (m : ℝ) + 1
      · obtain ⟨i, hi, hi'⟩ := ih h
        exact ⟨i, Nat.le_succ_of_le hi, hi'⟩
      · exact ⟨m+1, le_rfl, sub_nonneg.mpr (by push_cast; exact (lt_of_not_ge h).le),
          sub_le_iff_le_add'.mpr hm⟩
  have hp : 0 < (n : ℝ) + 1 := by positivity
  exact aux n (((n : ℝ) + 1) * t) (mul_nonneg hp.le ht.1) (mul_le_of_le_one_right hp.le ht.2)

private theorem band_param {n i : ℕ} (hi : i ≤ n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, coord n i t = a := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨(i + a) / (n + 1 : ℝ), ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1) hp.le,
    (div_le_one hp).mpr (add_le_add (by exact_mod_cast hi) ha.2)⟩, ?_⟩
  rw [coord, mul_div_cancel₀ _ hp.ne', add_sub_cancel_left]

private theorem adjacent {n i j : ℕ} {t : ℝ} (h : i < j)
    (hi : t ∈ band n i) (hj : t ∈ band n j) :
    j = i + 1 ∧ coord n i t = 1 ∧ coord n j t = 0 := by
  have h₁ : coord n i t ≤ 1 := hi.2
  have h₂ : 0 ≤ coord n j t := hj.1
  have h₃ : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold coord at *
  have he : (j : ℝ) = i + 1 := by linarith
  exact ⟨by exact_mod_cast he, by linarith, by linarith⟩

private theorem join_bands (n : ℕ) (v : ℕ → ℝ → ℂ)
    (matchAt : ∀ i < n, v i 1 = v (i+1) 0) :
    ∃ u : ℝ → ℂ, ∀ i ≤ n, ∀ t ∈ band n i, u t = v i (coord n i t) := by
  have order (i j : ℕ) (hj : j ≤ n) (t : ℝ) (hi' : t ∈ band n i) (hj' : t ∈ band n j)
      (hij : i < j) : v i (coord n i t) = v j (coord n j t) := by
    obtain ⟨e, ea, eb⟩ := adjacent hij hi' hj'
    rw [ea, eb, e, matchAt i (hij.trans_le hj)]
  have per (t : ℝ) : ∃ w, ∀ i ≤ n, t ∈ band n i → w = v i (coord n i t) := by
    by_cases h : ∃ j ≤ n, t ∈ band n j
    · obtain ⟨j, hj, hj'⟩ := h
      refine ⟨v j (coord n j t), ?_⟩
      intro i hi hi'
      rcases lt_trichotomy j i with lt | rfl | gt
      · exact order j i hi t hj' hi' lt
      · rfl
      · exact (order i j hj t hi' hj' gt).symm
    · exact ⟨0, fun i hi hi' => (h ⟨i, hi, hi'⟩).elim⟩
  choose u hu using per
  exact ⟨u, fun i hi t ht => hu t i hi ht⟩

private theorem continuous_bands (n : ℕ) {u : ℝ → ℂ}
    (hc : ∀ i ≤ n, ContinuousOn u (band n i)) : ContinuousOn u (Icc 0 1) := by
  let J (i : Fin (n+1)) := band n i.val
  refine ContinuousOn.mono ((locallyFinite_of_finite J).continuousOn_iUnion
    (fun i => band_closed n i.val) (fun i => hc i.val (Nat.le_of_lt_succ i.isLt))) ?_
  intro t ht
  obtain ⟨i, hi, hit⟩ := cover_bands n ht
  exact mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, hit⟩

private theorem orientation_bands (n : ℕ) {u : ℝ → ℂ}
    (turn : ∀ i ≤ n, ∀ t ∈ band n i, ∀ w ∈ band n i, t < w → 0 < wedge (u t) (u w))
    (t : ℝ) :
    ∀ᶠ w in 𝓝 t, w ∈ Ioo (0 : ℝ) 1 →
      (t < w → 0 < wedge (u t) (u w)) ∧ (w < t → wedge (u t) (u w) < 0) := by
  have near : ∀ᶠ w in 𝓝 t, ∀ i ∈ Iic n, w ∈ band n i → t ∈ band n i := by
    refine (eventually_all_finite (finite_Iic n)).mpr ?_
    intro i _
    by_cases hi : t ∈ band n i
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(band_closed n i).isOpen_compl.mem_nhds hi] with w hw
      exact fun he => (hw he).elim
  filter_upwards [near] with w hw
  intro ho
  obtain ⟨i, hi, hi'⟩ := cover_bands n (Ioo_subset_Icc_self ho)
  have ht := hw i hi hi'
  refine ⟨turn i hi t ht w hi', fun h => ?_⟩
  have hh := turn i hi w hi' t ht h
  unfold wedge at *
  linarith

private theorem first_coord (n : ℕ) : coord n 0 0 = 0 := by simp [coord]

private theorem last_coord (n : ℕ) : coord n n 1 = 1 := by simp [coord]

private theorem next_coord (n i : ℕ) (t : ℝ) :
    coord n i t = coord n (i+1) t + 1 := by
  simp only [coord, Nat.cast_add, Nat.cast_one]
  ring

private theorem rotate (i : Fin 3) : i + 2 + 1 = i := by
  revert i
  decide

private theorem rotate' (i : Fin 3) : i + 1 + 2 = i := by
  revert i
  decide

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
  {G : Plans R S} {x y : G.Index} {d e : Fin 3} {u : G.Point}

private theorem seam {v w : G.Index} {k j : Fin 3} {z : G.Point}
    (hs : G.Simple) (hp : G.bankPairs) (m : G.Match v w k j) (hz : G.OpenSide v k z) :
    G.inside z ∧ ∀ T, z ∈ G.seams.part T → T = v ∨ T = w := by
  have ho : ¬ G.outside v k := fun he => G.outside_free he w j m
  obtain ⟨r, f, mr, h, g⟩ := G.mate hs hp ho
  rw [h w j m]
  exact ⟨G.open_inside hs hp ho hz, G.paired_indices mr h g hz⟩

variable (L : G.OrderLink x y d e u)

private theorem index_inj (i : ℕ) (hi : i ≤ L.n) (j : ℕ) (hj : j ≤ L.n)
    (he : (L.c i).1 = (L.c j).1) : i = j := by
  have h := L.corner i hi
  rw [he] at h
  exact L.inj i hi j hj (Prod.ext he (G.unique_corner _ (h.trans (L.corner j hj).symm)))

private theorem origin (i : ℕ) (hi : i ≤ L.n) :
    G.site (L.c i).1 (L.c i).2 = G.seams.pos u :=
  congrArg G.seams.pos (L.corner i hi)

private theorem center_mem (i : ℕ) (hi : i ≤ L.n) :
    u ∈ G.seams.part (L.c i).1 := by
  have hm := G.corner_mem (L.c i).1 (L.c i).2
  rwa [L.corner i hi] at hm

/-- Common radius and concatenated direction field of the sectors. -/
private structure Sweep where
  sector : ∀ i, G.SingleSector (L.c i).1 (L.c i).2
  r : ℝ
  pos : 0 < r
  small : ∀ i ≤ L.n, r ≤ (sector i).r
  v : ℝ → ℂ
  along : ∀ i ≤ L.n, ∀ t ∈ band L.n i, v t = (sector i).u (coord L.n i t)

private theorem sweep : Nonempty (Sweep L) := by
  let C (i : ℕ) := Classical.choice (G.single_sector (L.c i).1 (L.c i).2)
  have h : ∀ i < L.n, (C i).u 1 = (C (i+1)).u 0 := by
    intro i hi
    rw [(C i).last, (C (i+1)).first, L.origin i hi.le, L.origin (i+1) hi, (L.step i hi).1]
  obtain ⟨v, hv⟩ := join_bands L.n (fun i => (C i).u) h
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image (Finset.range (L.n+1)) (fun i => (C i).r)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  exact ⟨⟨C, (C j).r, (C j).pos, fun i hi =>
    hmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), v, hv⟩⟩

variable {L}
namespace Sweep
variable (C : Sweep L)

private theorem cont : ContinuousOn C.v (Icc 0 1) := by
  apply continuous_bands L.n
  intro i hi
  exact ((C.sector i).cont.comp (coord_cont L.n i).continuousOn
    (show MapsTo (coord L.n i) (band L.n i) (Icc 0 1) from fun _ ht => ht)).congr (C.along i hi)

private theorem unit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖C.v t‖ = 1 := by
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  rw [C.along i hi t hit]
  exact (C.sector i).unit _ hit

private theorem turn (i : ℕ) (hi : i ≤ L.n) (t : ℝ) (ht : t ∈ band L.n i)
    (w : ℝ) (hw : w ∈ band L.n i) (lt : t < w) : 0 < wedge (C.v t) (C.v w) := by
  rw [C.along i hi t ht, C.along i hi w hw]
  exact (C.sector i).turn _ ht _ hw (coord_lt _ _ lt)

/-- A point on one arc, together with the possible types of that point. -/
private theorem arc {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (i : ℕ) (hi : i ≤ L.n)
    (ht : t ∈ band L.n i) :
    ∃ z ∈ G.seams.part (L.c i).1, G.seams.pos z = G.seams.pos u + s • C.v t ∧
      (coord L.n i t = 0 → G.OpenSide (L.c i).1 (L.c i).2 z) ∧
      (coord L.n i t = 1 → G.OpenSide (L.c i).1 ((L.c i).2+2) z) ∧
      (coord L.n i t ∈ Ioo (0 : ℝ) 1 →
        ∀ j, 0 < Gap.area (G.site (L.c i).1 j) (G.site (L.c i).1 (j+1)) (G.seams.pos z)) := by
  obtain ⟨hz, hf, hl, hh⟩ := (C.sector i).point s ⟨hs.1, hs.2.trans (C.small i hi)⟩
    (coord L.n i t) ht
  rw [← G.tile_image] at hz
  obtain ⟨z, hm, he⟩ := hz
  change G.seams.pos z = _ at he
  refine ⟨z, hm, ?_, ?_, ?_, ?_⟩
  · rw [he, L.origin i hi, C.along i hi t ht]
  · intro h
    refine ⟨hm, ?_⟩
    rw [he]
    exact hf h
  · intro h
    refine ⟨hm, ?_⟩
    rw [rotate, he]
    exact hl h
  · rw [he]
    exact hh

/-- The tile memberships of a positive-radius point remember its
angular parameter up to exactly the overlaps of consecutive bands. -/
private structure Spec (s t : ℝ) (z : G.Point) : Prop where
  pos : G.seams.pos z = G.seams.pos u + s • C.v t
  mem : ∀ i ≤ L.n, t ∈ band L.n i → z ∈ G.seams.part (L.c i).1
  loc : ∀ T, z ∈ G.seams.part T → ∃ j ≤ L.n, t ∈ band L.n j ∧ T = (L.c j).1
  inner : t ∈ Ioo (0 : ℝ) 1 → G.inside z

private theorem point (hs : G.Simple) (hp : G.bankPairs) (hx : G.outside x d)
    (hy : G.outside y e) {s t : ℝ} (hr : s ∈ Ioc 0 C.r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z, C.Spec s t z := by
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  obtain ⟨z, hm, he, hf, hl, hh⟩ := C.arc hr i hi hit
  have together (j : ℕ) (hj : j ≤ L.n) (hjt : t ∈ band L.n j) :
      z ∈ G.seams.part (L.c j).1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨rfl, h₁, _⟩ := adjacent h hit hjt
      exact (G.opposite_side (L.step i hj) (hl h₁)).1
    · exact hm
    · obtain ⟨rfl, _, h₀⟩ := adjacent h hjt hit
      exact (G.opposite_side (G.reverse (L.step j hi)) (hf h₀)).1
  have one (h : ∀ T, z ∈ G.seams.part T → T = (L.c i).1) :
      ∀ T, z ∈ G.seams.part T → ∃ j ≤ L.n, t ∈ band L.n j ∧ T = (L.c j).1 :=
    fun T hT => ⟨i, hi, hit, h T hT⟩
  have two (j : ℕ) (hj : j ≤ L.n) (hjt : t ∈ band L.n j)
      (h : G.inside z ∧ ∀ T, z ∈ G.seams.part T → T = (L.c i).1 ∨ T = (L.c j).1) :
      C.Spec s t z := by
    refine ⟨he, together, ?_, fun _ => h.1⟩
    intro T hT
    rcases h.2 T hT with hi' | hj'
    · exact ⟨i, hi, hit, hi'⟩
    · exact ⟨j, hj, hjt, hj'⟩
  refine ⟨z, ?_⟩
  have hh' : coord L.n i t ∈ Icc (0 : ℝ) 1 := hit
  rcases hh'.1.eq_or_lt with h₀ | h₀
  · have hf' := hf h₀.symm
    cases i with
    | zero =>
      have ho : G.outside (L.c 0).1 (L.c 0).2 := by rw [L.first]; exact hx
      refine ⟨he, together, one (fun _ hw => G.exposed_single ho hf'.1 hf'.2 hw), ?_⟩
      intro ht'
      have lt := coord_lt L.n 0 ht'.1
      rw [first_coord, ← h₀] at lt
      exact (lt_irrefl _ lt).elim
    | succ k =>
      have ha : coord L.n k t = 1 := by rw [next_coord, ← h₀, zero_add]
      have hk : t ∈ band L.n k := by
        change coord L.n k t ∈ Icc (0 : ℝ) 1
        rw [ha]
        exact ⟨zero_le_one, le_rfl⟩
      exact two k (Nat.le_of_succ_le hi) hk (seam hs hp (G.reverse (L.step k hi)) hf')
  rcases hh'.2.eq_or_lt with h₁ | h₁
  · have hl' := hl h₁
    rcases hi.eq_or_lt with rfl | hi'
    · have ho : G.outside (L.c L.n).1 ((L.c L.n).2+2) := by
        rw [L.last]
        exact (rotate' e).symm ▸ hy
      refine ⟨he, together, one (fun _ hw => G.exposed_single ho hl'.1 hl'.2 hw), ?_⟩
      intro ht'
      have lt := coord_lt L.n L.n ht'.2
      rw [last_coord, h₁] at lt
      exact (lt_irrefl _ lt).elim
    · have ha : coord L.n (i+1) t = 0 := by linarith [next_coord L.n i t]
      have hk : t ∈ band L.n (i+1) := by
        change coord L.n (i+1) t ∈ Icc (0 : ℝ) 1
        rw [ha]
        exact ⟨le_rfl, zero_le_one⟩
      exact two _ hi' hk (seam hs hp (L.step i hi') hl')
  obtain ⟨hin, hT⟩ := G.strict_inside hm (hh ⟨h₀, h₁⟩)
  exact ⟨he, together, one hT, fun _ => hin⟩

private structure Lift where
  f : ℝ → ℝ → G.Point
  center : ∀ t, f 0 t = u
  spec : ∀ s ∈ Ioc 0 C.r, ∀ t ∈ Icc (0 : ℝ) 1, C.Spec s t (f s t)

private theorem lift (hs : G.Simple) (hp : G.bankPairs) (hx : G.outside x d)
    (hy : G.outside y e) : Nonempty C.Lift := by
  let f (s t : ℝ) := if h : s ∈ Ioc 0 C.r ∧ t ∈ Icc (0 : ℝ) 1 then
    (C.point hs hp hx hy h.1 h.2).choose else u
  refine ⟨⟨f, fun t => by simp [f], ?_⟩⟩
  intro s hr t ht
  rw [show f s t = (C.point hs hp hx hy hr ht).choose from dite_eq_left ⟨hr, ht⟩]
  exact (C.point hs hp hx hy hr ht).choose_spec

variable {C}
namespace Lift
variable (F : C.Lift)

private theorem first {s : ℝ} (hs : s ∈ Ioc 0 C.r) : G.OpenSide x d (F.f s 0) := by
  have ht : (0 : ℝ) ∈ band L.n 0 := by
    change coord L.n 0 0 ∈ Icc (0 : ℝ) 1
    rw [first_coord]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨z, hm, he, hf, _⟩ := C.arc hs 0 (Nat.zero_le _) ht
  have h := F.spec s hs 0 ⟨le_rfl, zero_le_one⟩
  have eq := G.seams.injective _ (h.mem 0 (Nat.zero_le _) ht) hm (h.pos.trans he.symm)
  have hz := hf (first_coord _)
  rw [L.first, ← eq] at hz
  exact hz

private theorem last {s : ℝ} (hs : s ∈ Ioc 0 C.r) : G.OpenSide y e (F.f s 1) := by
  have ht : (1 : ℝ) ∈ band L.n L.n := by
    change coord L.n L.n 1 ∈ Icc (0 : ℝ) 1
    rw [last_coord]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨z, hm, he, _, hl, _⟩ := C.arc hs L.n le_rfl ht
  have h := F.spec s hs 1 ⟨zero_le_one, le_rfl⟩
  have eq := G.seams.injective _ (h.mem L.n le_rfl ht) hm (h.pos.trans he.symm)
  have hz := hl (last_coord _)
  rw [L.last, ← eq] at hz
  change G.OpenSide y (e+1+2) (F.f s 1) at hz
  rwa [rotate'] at hz

private theorem mem_iff {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (ht : t ∈ Icc (0 : ℝ) 1)
    (i : ℕ) (hi : i ≤ L.n) : F.f s t ∈ G.seams.part (L.c i).1 ↔ t ∈ band L.n i := by
  have h := F.spec s hs t ht
  refine ⟨fun hm => ?_, h.mem i hi⟩
  obtain ⟨j, hj, hjt, he⟩ := h.loc _ hm
  rwa [L.index_inj i hi j hj he]

private theorem closed (s : ℝ) (hs : s ∈ Ioc 0 C.r) (T : Set G.Point)
    (hT : T ∈ G.sheets.tiles) : IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ T} := by
  obtain ⟨w, rfl⟩ := hT
  by_cases hw : ∃ i ≤ L.n, w = (L.c i).1
  · obtain ⟨i, hi, rfl⟩ := hw
    have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ G.seams.part (L.c i).1} =
        Icc 0 1 ∩ band L.n i := by
      ext t
      exact and_congr_right (fun ht => F.mem_iff hs ht i hi)
    rw [he]
    exact isClosed_Icc.inter (band_closed L.n i)
  · have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ G.seams.part w} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht, hm⟩
      obtain ⟨j, hj, _, he⟩ := (F.spec _ hs _ ht).loc w hm
      exact hw ⟨j, hj, he⟩
    rw [he]
    exact isClosed_empty

private theorem simple (s : ℝ) (hs : s ∈ Ioc 0 C.r) : InjOn (F.f s) (Icc 0 1) := by
  intro t ht w hw he
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  have hiw : w ∈ band L.n i := by
    rw [← F.mem_iff hs hw i hi, ← he]
    exact (F.spec _ hs _ ht).mem i hi hit
  have h := (F.spec s hs t ht).pos
  rw [he, (F.spec s hs w hw).pos] at h
  have eq : C.v w = C.v t := smul_right_injective ℂ hs.1.ne' (add_left_cancel h)
  have zero : wedge (C.v t) (C.v t) = 0 := by unfold wedge; ring
  rcases lt_trichotomy t w with hlt | hlt | hlt
  · have hh := C.turn i hi t hit w hiw hlt
    rw [eq, zero] at hh
    exact (lt_irrefl _ hh).elim
  · exact hlt
  · have hh := C.turn i hi w hiw t hit hlt
    rw [eq, zero] at hh
    exact (lt_irrefl _ hh).elim

private theorem covers (hx : G.outside x d) (hy : G.outside y e) :
    G.sheets.Supported u {z | G.inside z → ∃ s ∈ Ioc 0 C.r, ∃ t ∈ Ioo (0 : ℝ) 1,
      F.f s t = z} := by
  refine ⟨C.r, C.pos, ?_⟩
  rintro z ⟨_, ⟨T, rfl⟩, hu, hz⟩ hd hi
  have h0 := L.corner 0 (Nat.zero_le _)
  rw [L.first] at h0
  change G.corner x d = u at h0
  have hu' : ¬ G.inside u := by
    rw [← h0]
    exact fun hn => hn ⟨x, d, hx, G.corner_mem _ _, left_mem_segment ℝ _ _⟩
  have ne : G.seams.pos z ≠ G.seams.pos u := by
    intro he
    have eq := G.seams.injective T hz hu he
    exact hu' (eq ▸ hi)
  have hmem : G.corner x d ∈ G.seams.part T := by rwa [h0]
  obtain ⟨k, hk⟩ := G.corner_transport hmem
  obtain ⟨i, hle, hidx⟩ := L.cover T k (hk.trans h0)
  have hm : z ∈ G.seams.part (L.c i).1 := by rw [hidx]; exact hz
  have ht := G.tri_mem hm
  have hne : G.seams.pos z ≠ G.site (L.c i).1 (L.c i).2 := by rw [L.origin i hle]; exact ne
  have hdist : dist (G.seams.pos z) (G.site (L.c i).1 (L.c i).2) < (C.sector i).r := by
    rw [L.origin i hle]
    exact lt_of_lt_of_le hd (C.small i hle)
  obtain ⟨s, hs, w, hw, he⟩ := (C.sector i).cover _ ht hne hdist
  rw [L.origin i hle] at he
  have len : dist (G.seams.pos z) (G.seams.pos u) = s := by
    rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, (C.sector i).unit _ hw,
      mul_one, Real.norm_eq_abs, abs_of_pos hs.1]
  have hs' : s ∈ Ioc 0 C.r := ⟨hs.1, len.symm.le.trans (le_of_lt hd)⟩
  obtain ⟨t, hct, ht'⟩ := band_param hle hw
  have hit : t ∈ band L.n i := by
    change coord L.n i t ∈ Icc (0 : ℝ) 1
    rwa [ht']
  have H := F.spec s hs' t hct
  have eq : F.f s t = z := by
    apply G.seams.injective _ (H.mem i hle hit) hm
    rw [H.pos, C.along i hle t hit, ht', he]
  have hin : G.inside (F.f s t) := by rwa [eq]
  refine ⟨s, hs', t, ⟨lt_of_le_of_ne hct.1 ?_, lt_of_le_of_ne hct.2 ?_⟩, eq⟩
  · intro h
    rw [← h] at hin
    have hf := F.first hs'
    exact hin ⟨x, d, hx, hf.1, openSegment_subset_segment ℝ _ _ hf.2⟩
  · intro h
    rw [h] at hin
    have hl := F.last hs'
    exact hin ⟨y, e, hy, hl.1, openSegment_subset_segment ℝ _ _ hl.2⟩

end Lift
end Sweep

/-- Every ordered chain of all the corners at a mark gives the full
polar chart from the outgoing side to the incoming side. Simplicity
is checked on the actual sheets, with no bound on the total angle. -/
theorem fan (L : G.OrderLink x y d e u) (hs : G.Simple) (hp : G.bankPairs)
    (hx : G.outside x d) (hy : G.outside y e) :
    Nonempty (G.sheets.FanChart G.inside u {w | G.OpenSide x d w} {w | G.OpenSide y e w}) := by
  obtain ⟨C⟩ := L.sweep
  obtain ⟨F⟩ := C.lift hs hp hx hy
  refine ⟨⟨C.r, C.pos, C.v, fun t ht => C.unit t (Ioo_subset_Icc_self ht), F.f,
    fun t _ => F.center t, ?_, ?_, C.cont, F.closed, F.simple, fun _ hr => F.first hr,
    fun _ hr => F.last hr, fun s hr t ht => (F.spec s hr t (Ioo_subset_Icc_self ht)).inner ht,
    fun t _ => orientation_bands L.n C.turn t, F.covers hx hy⟩⟩
  · intro s hr t ht
    rcases hr.1.eq_or_lt with rfl | h
    · rw [F.center, zero_smul, add_zero]
    · exact (F.spec s ⟨h, hr.2⟩ t ht).pos
  · intro t ht
    obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
    refine ⟨G.seams.part (L.c i).1, mem_range_self _, ?_⟩
    intro s hr
    rcases hr.1.eq_or_lt with rfl | h
    · rw [F.center]
      exact L.center_mem i hi
    · exact (F.spec s ⟨h, hr.2⟩ t ht).mem i hi hit

end GilbertPollak.Plane.Plans.OrderLink
end
end

/-! ## MeshOrderLink -/
section
/-! Ordered boundary fans after identification of the banks. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)
variable {i j : Fin (R.n + 1)} {k m : ℕ} {u : G.Point} {x y : G.Index} {d e : Fin 3}

private theorem turn (d : Fin 3) : d+2+1 = d := by
  revert d
  decide

private theorem first_pos (i : Fin (R.n+1)) :
    (G i).pos (G i).C.inner.length = R.p i := by
  have he := (G i).C.stop
  rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at he
  have h := (G i).slots.2.2 _ _ he
  rwa [Nat.add_sub_cancel] at h

private theorem bank_leaf (h : G.bankSlot i k) (hm : (G i).pos k ∈ insert a P) :
    k = (G i).last ∨ k = (G i).C.inner.length := by
  rcases h with he|hl
  · exact .inl he
  rcases hl.eq_or_lt with he|lt
  · exact .inr he
  let L := (G i).C.first :: (G i).C.inner
  have hk : k < L.length := by simpa [L] using Nat.lt_succ_of_lt lt
  have ht : k < L.dropLast.length := by simpa [L] using lt
  have eq : (G i).pos k = L[k] := by
    simpa only [zero_add] using (G i).slots.2.1 k L[k] (getElem?_pos L k hk)
  have mem : L[k] ∈ L.dropLast := by
    simpa only [List.getElem_dropLast] using List.getElem_mem (l := L.dropLast) ht
  rw [eq] at hm
  exact ((G i).C.junctions _ mem hm).elim

private theorem next_inj {i j : Fin (R.n+1)}
    (he : R.p (Network.nextMark R.n i) = R.p (Network.nextMark R.n j)) (ha : a ∉ P) :
    i = j := by
  have bound (x : Fin (R.n+1)) : Network.nextMark R.n x ≤ R.n := by
    unfold Network.nextMark
    split <;> omega
  have hn := R.sites_distinct ha ⟨Nat.zero_le _,bound i⟩ ⟨Nat.zero_le _,bound j⟩ he
  unfold Network.nextMark at hn
  apply Fin.ext
  split_ifs at hn <;> omega

/-- A corner at a boundary mark lies in one of the gaps containing
its incoming and outgoing perimeter darts. -/
private theorem corner_gaps (ha : a ∉ P) (reg : G.Regular)
    (hx : G.outside x d) (hy : G.outside y e)
    (hxu : G.corner x d = u) (hyu : G.corner y (e+1) = u)
    (v : G.Index) (w : Fin 3) (hz : G.corner v w = u) :
    v.1 = x.1 ∨ v.1 = y.1 := by
  by_cases hvx : v.1 = x.1
  · exact .inl hvx
  by_cases hvy : v.1 = y.1
  · exact .inr hvy
  have s₁ := G.at_slot x d
  have s₂ := G.at_slot y (e+1)
  have s₃ := G.at_slot v w
  rw [hxu] at s₁
  rw [hyu] at s₂
  rw [hz] at s₃
  have h₁ := reg.separate (Ne.symm hvx) s₁ s₃
  have h₂ := reg.separate (Ne.symm hvy) s₂ s₃
  have h₃ := reg.separate hvx s₃ s₁
  have hm := (G.outside_terminals hx).1
  have ex : G.slot x d = (G x.1).C.inner.length := by
    unfold bankSlot at h₁
    unfold outside at hx
    omega
  have ey : G.slot y (e+1) = (G y.1).last := by
    unfold bankSlot at h₂
    unfold outside at hy
    omega
  have mem : (G v.1).pos (G.slot v w) ∈ insert a P := by
    rw [← G.slot_pos s₃, G.slot_pos s₁]
    exact hm
  rcases G.bank_leaf h₃ mem with hlast|hfirst
  · have eq := (G.slot_pos s₃).symm.trans (G.slot_pos s₂)
    rw [hlast,ey] at eq
    exact .inr (next_inj ((G v.1).slots.first.1.symm.trans (eq.trans (G y.1).slots.first.1)) ha)
  · have eq := (G.slot_pos s₃).symm.trans (G.slot_pos s₁)
    rw [hfirst,ex,G.first_pos,G.first_pos] at eq
    exact .inl (Fin.ext (R.sites_distinct ha ⟨Nat.zero_le _,Nat.le_of_lt_succ v.1.isLt⟩
      ⟨Nat.zero_le _,Nat.le_of_lt_succ x.1.isLt⟩ eq))

private theorem slot_corner (L : G.SlotOrder i k) (s : G.Slot i k u) (t : ℕ) (ht : t ≤ L.n) :
    G.corner (L.c t).1 (L.c t).2 = u :=
  G.slot_agree ⟨_,_,L.gap t ht,L.slot t ht,rfl⟩ s

private theorem slot_cover (L : G.SlotOrder i k) (reg : G.Regular) (s : G.Slot i k u)
    (hi : x.1 = i) (hx : G.corner x d = u) : ∃ t ≤ L.n, L.c t = (x,d) :=
  L.cover x d hi (reg.unique ⟨x,d,hi,rfl,hx⟩ s)

private theorem slot_first (L : G.SlotOrder i k) (hi : x.1 = i) (hd : G.slot x d = k)
    (hx : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1))) : L.c 0 = (x,d) := by
  have hg := L.gap 0 (Nat.zero_le _)
  have hs := L.slot 0 (Nat.zero_le _)
  exact G.first_dart (d := (L.c 0).2) (e := d) (hg.trans hi.symm) (hs.trans hd.symm)
    (by rw [hg,hs]; exact L.first) hx

private theorem slot_last (L : G.SlotOrder i k) (hi : y.1 = i) (he : G.slot y (e+1) = k)
    (hy : Gap.Border 0 (G y.1).last (G.slot y e) (G.slot y (e+1))) : L.c L.n = (y,e+1) := by
  have hg := L.gap L.n le_rfl
  have hs := L.slot L.n le_rfl
  have eq := G.last_dart (d := (L.c L.n).2+2) (e := e) (hg.trans hi.symm)
    (by rw [turn,hs,he]) (by rw [turn,hg,hs]; exact L.last) hy
  rw [turn] at eq
  exact eq

/-- The last incoming ray of the first fan is paired to the first
outgoing ray of the second fan. The matching is at the level of darts. -/
private theorem bridge (reg : G.Regular) (hp : G.bankPairs)
    (L : G.SlotOrder i k) (M : G.SlotOrder j m) (hk : k ≤ (G i).C.inner.length)
    (s : G.Slot i k u) (t : G.Slot j m u)
    (cover : ∀ v w, G.corner v w = u → v.1 = i ∨ v.1 = j) :
    G.Match (L.c L.n).1 (M.c 0).1 ((L.c L.n).2+2) (M.c 0).2 := by
  let z := L.c L.n
  have hg : z.1.1 = i := L.gap L.n le_rfl
  have hs : G.slot z.1 z.2 = k := L.slot L.n le_rfl
  have hb : G.bank z.1 (z.2+2) := by
    unfold bank
    rw [turn,hg,hs]
    have hl : Gap.Border 0 (G i).last (G.slot z.1 (z.2+2)) k := L.last
    unfold Gap.Border at hl
    omega
  obtain ⟨j',hj',⟨v,w,hv,hm⟩,_⟩ := hp z.1 (z.2+2) hb
  have ne : v.1 ≠ z.1.1 := hv ▸ hj'
  have hvb := (hm.2.2.resolve_left (fun h => ne h.1.symm)).2.2
  have hvu := G.matched_corner (G.reverse hm)
  rw [turn] at hvu
  have eq := hvu.trans (G.slot_corner L s L.n le_rfl)
  have hj := (cover v w eq).resolve_left (fun h => ne (h.trans hg.symm))
  have hs' := reg.unique (show G.Slot j (G.slot v w) u from ⟨v,w,hj,rfl,eq⟩) t
  have border : Gap.Border 0 (G v.1).last (G.slot v w) (G.slot v (w+1)) := by
    rcases hvb with ha|⟨hlt,he⟩
    · exact .inr ha
    exact .inl ⟨Nat.zero_le _,he,G.slot_le _ _⟩
  rw [G.slot_first M hj hs' border]
  exact hm

private theorem two_fans (reg : G.Regular)
    (L : G.SlotOrder i k) (M : G.SlotOrder j m) (hne : i ≠ j)
    (s : G.Slot i k u) (t : G.Slot j m u)
    (cover : ∀ v w, G.corner v w = u → v.1 = i ∨ v.1 = j)
    (hfirst : L.c 0 = (x,d)) (hlast : M.c M.n = (y,e+1))
    (hstep : G.Match (L.c L.n).1 (M.c 0).1 ((L.c L.n).2+2) (M.c 0).2) :
    Nonempty (G.OrderLink x y d e u) := by
  let c (r : ℕ) := if r ≤ L.n then L.c r else M.c (r - (L.n+1))
  have lo (r : ℕ) (h : r ≤ L.n) : c r = L.c r := ite_eq_left h
  have hi (r : ℕ) (h : L.n < r) : c r = M.c (r - (L.n+1)) := ite_eq_right (not_le.mpr h)
  have diff (r q : ℕ) (hr : r ≤ L.n) (hq : q ≤ M.n) (h : L.c r = M.c q) : False := by
    have hg := L.gap r hr
    rw [h,M.gap q hq] at hg
    exact hne hg.symm
  refine ⟨⟨L.n+1+M.n,c,(lo 0 (Nat.zero_le _)).trans hfirst,?_,?_,?_,?_,?_⟩⟩
  · rw [hi (L.n+1+M.n) (by omega),Nat.add_sub_cancel_left]
    exact hlast
  · intro r hr
    rcases le_or_gt r L.n with h|h
    · rw [lo r h]
      exact G.slot_corner L s r h
    · rw [hi r h]
      exact G.slot_corner M t _ (by omega)
  · intro r hr q hq he
    rcases le_or_gt r L.n with ar|ar <;> rcases le_or_gt q L.n with aq|aq
    · rw [lo r ar,lo q aq] at he
      exact L.inj r ar q aq he
    · rw [lo r ar,hi q aq] at he
      exact (diff r _ ar (by omega) he).elim
    · rw [hi r ar,lo q aq] at he
      exact (diff q _ aq (by omega) he.symm).elim
    · rw [hi r ar,hi q aq] at he
      have h := M.inj (r - (L.n+1)) (by omega) (q - (L.n+1)) (by omega) he
      omega
  · intro v w hw
    rcases cover v w hw with hv|hv
    · obtain ⟨r,hr,he⟩ := G.slot_cover L reg s hv hw
      exact ⟨r,by omega,(lo r hr).trans he⟩
    · obtain ⟨r,hr,he⟩ := G.slot_cover M reg t hv hw
      exact ⟨L.n+1+r,by omega,by rw [hi (L.n+1+r) (by omega),Nat.add_sub_cancel_left,he]⟩
  · intro r hr
    rcases lt_trichotomy r L.n with h|h|h
    · rw [lo r h.le,lo (r+1) h]
      exact L.step r h
    · rw [h,lo _ le_rfl,hi (L.n+1) (by omega),Nat.sub_self]
      exact hstep
    · rw [hi r h,hi (r+1) (by omega),
        show r+1-(L.n+1) = r-(L.n+1)+1 by omega]
      exact M.step _ (by omega)

/-- At an extra mark the entire link is one numbered fan. At an original
leaf, concatenate the two numbered fans along the paired bank edge. -/
theorem order_link (ha : a ∉ P) (reg : G.Regular) (hp : G.bankPairs)
    (x y : G.Index) (d e : Fin 3) (u : G.Point)
    (hx : G.outside x d) (hy : G.outside y e)
    (hxu : G.corner x d = u) (hyu : G.corner y (e+1) = u) :
    Nonempty (G.OrderLink x y d e u) := by
  have cover := G.corner_gaps ha reg hx hy hxu hyu
  have s : G.Slot x.1 (G.slot x d) u := ⟨x,d,rfl,rfl,hxu⟩
  have t : G.Slot y.1 (G.slot y (e+1)) u := ⟨y,e+1,rfl,rfl,hyu⟩
  obtain ⟨L⟩ := G.slot_order x.1 _ (G.slot_le x d)
  have f : L.c 0 = (x,d) := G.slot_first L rfl rfl (.inl ⟨Nat.zero_le _,hx.2⟩)
  by_cases h : x.1 = y.1
  · have same := reg.unique (show G.Slot x.1 (G.slot y (e+1)) u from h.symm ▸ t) s
    have g : L.c L.n = (y,e+1) :=
      G.slot_last L h.symm same (.inl ⟨Nat.zero_le _,hy.2⟩)
    refine ⟨⟨L.n,L.c,f,g,G.slot_corner L s,L.inj,?_,L.step⟩⟩
    intro v w hw
    exact G.slot_cover L reg s ((cover v w hw).elim id (fun e => e.trans h.symm)) hw
  obtain ⟨M⟩ := G.slot_order y.1 _ (G.slot_le y (e+1))
  have g : M.c M.n = (y,e+1) := G.slot_last M rfl rfl (.inl ⟨Nat.zero_le _,hy.2⟩)
  have hk : G.slot x d ≤ (G x.1).C.inner.length := by
    have h₁ := reg.separate h s t
    unfold bankSlot at h₁
    unfold outside at hx
    omega
  exact G.two_fans reg L M h s t cover f g (G.bridge reg hp L M hk s t cover)

end GilbertPollak.Plane.Plans
end
end

/-! ## JunctionFan -/
section
/-!
The three rows through a trivalent tree junction contribute exactly
the sectors of a full disk fan. Row membership always uses the glued
point, so equal developed positions on other sheets cause no ambiguity.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap

variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}
  (G : Plans R S) {f : ℕ → List ℂ}

private structure RowFan (u : G.Point) (i : ℕ) (a b c : ℂ) : Prop where
  covers : ∀ z, ClosedAngle a b c z →
    ∃ (x : G.Index) (d : Fin 3), G.corner x d = u ∧ G.closedCone x d z
  strict : ∀ (x : G.Index) (d : Fin 3), x.1.val = i → G.corner x d = u →
    ∀ z, G.openCone x d z → InAngle a b c z
  separate : ∀ (x y : G.Index) (d e : Fin 3), x.1.val = i → y.1.val = i →
    G.corner x d = u → G.corner y e = u → ∀ z, G.openCone x d z → G.openCone y e z →
    x = y

/-- In the same row use the triangulated sector. In different rows the
shared bounding ray separates the two open sectors. -/
private theorem combine_fans {u : G.Point} {i k j : ℕ} {a b c d : ℂ}
    (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b)
    (bal : ray b a + ray b c + ray b d = 0)
    (left : G.RowFan u i c b a) (middle : G.RowFan u k d b c)
    (right : G.RowFan u j a b d)
    (rows : ∀ (x : G.Index) (e : Fin 3), G.corner x e = u →
      x.1.val = i ∨ x.1.val = k ∨ x.1.val = j) :
    G.diskFan u := by
  constructor
  · intro z
    rcases three_angles ha hc hd bal z with h | h | h
    · exact left.covers z h
    · exact middle.covers z h
    · exact right.covers z h
  · intro x y e e' hx hy z hz hz'
    have xl h := left.strict x e h hx z hz
    have xm h := middle.strict x e h hx z hz
    have xr h := right.strict x e h hx z hz
    have yl h := left.strict y e' h hy z hz'
    have ym h := middle.strict y e' h hy z hz'
    have yr h := right.strict y e' h hy z hz'
    rcases rows x e hx with h | h | h <;> rcases rows y e' hy with g | g | g
    · exact left.separate x y e e' h g hx hy z hz hz'
    · exact (disjoint_angles (xl h) (ym g)).elim
    · exact (disjoint_angles (yr g) (xl h)).elim
    · exact (disjoint_angles (yl g) (xm h)).elim
    · exact middle.separate x y e e' h g hx hy z hz hz'
    · exact (disjoint_angles (xm h) (yr g)).elim
    · exact (disjoint_angles (xr h) (yl g)).elim
    · exact (disjoint_angles (ym g) (xr h)).elim
    · exact right.separate x y e e' h g hx hy z hz hz'

/-- Only bank occurrences are used in this comparison. In particular
the conclusion need not hold for arbitrary marked copies of a leaf. -/
private theorem same_visit (reg : G.Regular) {i j : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit j v) (he : G.seams.pos u = G.seams.pos v) :
    u = v := by
  obtain ⟨_, _, _, hb, hs⟩ := hu
  obtain ⟨_, _, _, hc, ht⟩ := hv
  exact reg.across hs ht hb hc ((G.slot_pos hs).symm.trans (he.trans (G.slot_pos ht)))

/-- Convert a recorded turn into the sector at a prescribed bank point.
Regularity identifies the occurrence in this row with that point. -/
private theorem row_fan (hf : G.Follows f) (reg : G.Regular)
    {u : G.Point} {m i : ℕ} {a b c : ℂ}
    (visit : G.Visit m u) (pos : G.seams.pos u = b)
    (hi : i ≤ R.n) (turn : [a,b,c] <:+: f i) : G.RowFan u i a b c := by
  let row : Fin (R.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨k, M, hk, hb, hd⟩ := G.slot_of_turn hf (i := row) turn
  obtain ⟨v, hv⟩ := reg.exists_slot row k (hk.trans (G.slot_below row)).le
  have hv' : G.Visit i v := ⟨row, k, rfl, Or.inr hk.le, hv⟩
  have eq : v = u := G.same_visit reg hv' visit
    (((G.slot_pos hv).trans hb).trans pos.symm)
  subst v
  obtain ⟨cover, sep⟩ := G.fan_at_slot reg hk hv hd
  have strict := G.open_at_slot reg hk hv hd
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, d, _, hx, hc⟩ := (cover z).mp hz
    exact ⟨x, d, hx, hc⟩
  · intro x d hx
    exact strict x d (Fin.ext hx)
  · intro x y d e hx hy
    exact sep x y d e (Fin.ext hx) (Fin.ext hy)

/-- At an interior corner, every incident triangle belongs to one of the
three rows through the junction, and their sectors give a complete fan. -/
theorem junction_fan (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {x : G.Index} {d : Fin 3} (hu : G.inside (G.corner x d)) :
    G.diskFan (G.corner x d) := by
  have slot := G.at_slot x d
  have hk := (G.inside_slot reg slot).mp hu
  have visit : G.Visit x.1.val (G.corner x d) := ⟨x.1, _, rfl, Or.inr hk.le, slot⟩
  have pos := G.slot_pos slot
  obtain ⟨q, r, turn⟩ := G.turn_of_slot hf hk
  obtain ⟨i, k, j, J⟩ := T.junction_of_internal R.hu (Nat.zero_le _)
    (Nat.le_of_lt_succ x.1.isLt) turn
  obtain ⟨a, c, d', ha, hc, hd, ti, tk, tj, bal, _⟩ := J.turns
  have hkj := J.tw.le.trans J.hi
  have hij := J.st.le.trans hkj
  refine G.combine_fans ha hc hd bal
    (G.row_fan hf reg visit pos hij ti)
    (G.row_fan hf reg visit pos hkj tk)
    (G.row_fan hf reg visit pos J.hi tj) ?_
  intro y e he
  have sy := G.at_slot y e
  have hy : G.inside (G.corner y e) := he.symm ▸ hu
  have hky := (G.inside_slot reg sy).mp hy
  have vy : G.Visit y.1.val (G.corner y e) := ⟨y.1, _, rfl, Or.inr hky.le, sy⟩
  have hm := G.visit_member hf vy
  rw [he, pos] at hm
  exact J.only _ (Nat.zero_le _) (Nat.le_of_lt_succ y.1.isLt) hm

/-- A reciprocal triangle determines a single interior point belonging
to all three numbered gaps of the glued disk. -/
theorem triple_point (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i k j : ℕ) (h : R.E i k) (g : R.E k j) (p : R.E i j) :
    ∃ u, G.inside u ∧ G.gap k u ∧ G.gap i u ∧ G.gap j u := by
  obtain ⟨b, J⟩ := T.junction_of_triangle R.hu h g p
  obtain ⟨a, c, d, _, _, _, ti, tk, tj, _⟩ := J.turns
  have hkj := J.tw.le.trans J.hi
  obtain ⟨u, vu, pu, hu⟩ := G.turn_visit reg hf hkj tk
  obtain ⟨v, vv, pv, _⟩ := G.turn_visit reg hf (J.st.le.trans hkj) ti
  obtain ⟨w, vw, pw, _⟩ := G.turn_visit reg hf J.hi tj
  have ev := G.same_visit reg vv vu (pv.trans pu.symm)
  have ew := G.same_visit reg vw vu (pw.trans pu.symm)
  exact ⟨u, hu, G.visit_gap vu, ev ▸ G.visit_gap vv, ew ▸ G.visit_gap vw⟩

end GilbertPollak.Plane.Plans
end
end

/-! ## BankSupport -/
section
/-!
Support along a directed bank edge. At an endpoint, the slot registration
identifies that edge with one of the two arms of the original bank turn.
Every incident triangle from the same gap lies in its closed sector.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap Set
open scoped Classical

variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}
  (G : Plans R S) {f : ℕ → List ℂ}

/-- In the row of a gap the last slot precedes slot zero. At an internal
slot the next two entries of the dropped row are the slot and its successor. -/
theorem registered_turn (i : Fin (R.n+1)) (k : ℕ) (hk : k < (G i).C.inner.length) :
    ∃ M, (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k =
      (G i).pos (if k = 0 then (G i).last else k-1)::(G i).pos k::(G i).pos (k+1)::M := by
  let row := R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner
  have entry (j : ℕ) (hj : j ≤ (G i).C.inner.length) : row[j+1]? = some ((G i).pos j) := by
    have hlen : j < ((G i).C.first::(G i).C.inner).length := by
      rw [List.length_cons]
      exact Nat.lt_succ_of_le hj
    have h := List.getElem?_eq_getElem hlen
    have reg := (G i).slots.2.1 j _ h
    rw [zero_add] at reg
    exact h.trans (congrArg some reg.symm)
  have prev : row[k]? = some ((G i).pos (if k = 0 then (G i).last else k-1)) := by
    cases k with
    | zero => exact congrArg some (G i).slots.first.1.symm
    | succ j => exact entry j (by omega)
  have step {j : ℕ} {v : ℂ} (h : row[j]? = some v) : row.drop j = v :: row.drop (j+1) := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact List.drop_eq_getElem_cons hl
  refine ⟨row.drop (k+3), ?_⟩
  change row.drop k = _
  rw [step prev, step (entry k hk.le), step (entry (k+1) hk)]

private theorem support_at_slot (reg : G.Regular) {i : Fin (R.n+1)} {k : ℕ} {u : G.Point}
    (hu : G.Slot i k u) (hk : k < (G i).C.inner.length) {y : G.Index}
    (he : y.1 = i) (hy : u ∈ G.seams.part y) {z : ℂ} (hz : z ∈ G.triangle y) :
    ClosedAngle ((G i).pos (if k = 0 then (G i).last else k-1))
      ((G i).pos k) ((G i).pos (k+1)) z := by
  obtain ⟨M, hM⟩ := G.registered_turn i k hk
  have fan := (G.fan_at_slot reg hk hu hM).1 z
  obtain ⟨x,d,_,_,rfl⟩ := hu
  obtain ⟨e,hc⟩ := G.corner_transport hy
  have h := G.side_support y (e+2) hz
  rw [show e+2+1 = e by fin_cases e <;> rfl] at h
  exact fan.mpr ⟨y,e,he,hc,h,G.side_support y e hz⟩

/-- All triangles of the same gap incident to an interior point of a
closed bank side lie to its left, including at a junction of the tree. -/
theorem bank_support (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {x : G.Index} {d : Fin 3} {u : G.Point} (hb : G.bank x d)
    (hu : G.ClosedSide x d u) (hi : G.inside u) {y : G.Index} (he : y.1 = x.1)
    (hy : u ∈ G.seams.part y) {z : ℂ} (hz : z ∈ G.triangle y) :
    0 ≤ area (G.site x d) (G.site x (d+1)) z := by
  have line := hu.2
  rw [← insert_endpoints_openSegment] at line
  rcases line with h | h | h
  · have slot : G.Slot x.1 (G.slot x d) u :=
      ⟨x,d,rfl,rfl,G.seams.injective x (G.corner_mem _ _) hu.1 (Eq.symm h)⟩
    have hk := (G.inside_slot reg slot).mp hi
    have angle := G.support_at_slot reg slot hk he hy hz
    rcases hb with ⟨hl,_⟩ | ⟨_,ht⟩
    · rw [hl] at hk
      exact (not_lt_of_ge (G.slot_below x.1).le hk).elim
    · unfold site
      rw [ht]
      exact angle.2
  · have slot : G.Slot x.1 (G.slot x (d+1)) u :=
      ⟨x,d+1,rfl,rfl,G.seams.injective x (G.corner_mem _ _) hu.1 (Eq.symm h)⟩
    have hk := (G.inside_slot reg slot).mp hi
    have angle := G.support_at_slot reg slot hk he hy hz
    have prev : (if G.slot x (d+1) = 0 then (G x.1).last else G.slot x (d+1)-1) =
        G.slot x d := by
      rcases hb with ⟨hl,ht⟩ | ⟨_,ht⟩
      · simp [ht, hl]
      · simp [ht]
    rw [prev] at angle
    exact angle.1
  · have hp := G.pairs_of_trace T hf
    have hxy : x = y := by
      by_contra hn
      obtain ⟨e,m⟩ := G.open_match (G.simple_of_trace T hf) hp hn ⟨hu.1,h⟩ hy
      obtain ⟨j,hj,_,hj'⟩ := hp x d hb
      exact hj ((hj' y e m).symm.trans he)
    subst y
    exact G.side_support x d hz

end GilbertPollak.Plane.Plans
end
end

/-! ## MeshLocal -/
section
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Metric Set Filter
open scoped Classical Topology

namespace Sheets.Window
variable {D : Type} {B : Sheets D} {x : D} {K : Set ℂ} (C : B.Window x K)

def shrink (r : ℝ) (hr : 0 < r) : B.Window x K where
  r := min C.r r
  pos := lt_min C.pos hr
  lift := C.lift
  center := C.center
  locality v hv := C.locality v ⟨mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hv.1)).1,hv.2⟩
  unique v hv := C.unique v ⟨mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hv.1)).1,hv.2⟩
  dev v hv := C.dev v ⟨mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hv.1)).1,hv.2⟩
  around y hy hd := C.around y hy (lt_min_iff.mp hd).1

include C in
theorem lands {U : Set D} (h : B.Supported x U) :
    ∃ W : B.Window x K, ∀ v ∈ ball (0 : ℂ) W.r ∩ K, W.lift v ∈ U := by
  obtain ⟨r,hr,hu⟩ := h
  let W := C.shrink r hr
  refine ⟨W,?_⟩
  intro v hv
  apply hu _ (W.locality v hv)
  rw [W.dev v hv,dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
  exact (lt_min_iff.mp (show dist v 0 < min C.r r from hv.1)).2

end Sheets.Window

namespace Plans
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

def Incident (u v : G.Point) : Prop :=
  (∀ x, v ∈ G.seams.part x → u ∈ G.seams.part x) ∧
  (∀ x d, G.ClosedSide x d v → G.ClosedSide x d u)

theorem incident_near (u : G.Point) : G.sheets.Supported u {v | G.Incident u v} := by
  obtain ⟨t,h⟩ := G.sheets.induce
  let _ : TopologicalSpace G.Point := t
  let _ : T2Space G.Point := h.1
  apply (h.2.2.2 _ _).mp
  have tile (x : G.Index) : IsClosed (G.seams.part x) :=
    (h.2.2.1 _ (mem_range_self x)).isClosed
  have side (x : G.Index) (d : Fin 3) : IsClosed {v | G.ClosedSide x d v} := by
    have hc : IsClosed (segment ℝ (G.site x d) (G.site x (d+1))) := by
      rw [← convexHull_pair]
      exact (Set.finite_singleton _ |>.insert _).isClosed_convexHull ℝ
    exact (tile x).inter (hc.preimage h.2.1)
  have stab (U : Set G.Point) (hc : IsClosed U) : ∀ᶠ v in 𝓝 u, v ∈ U → u ∈ U := by
    by_cases hu : u ∈ U
    · exact Eventually.of_forall fun _ _ => hu
    · exact (eventually_mem_set.mpr (hc.isOpen_compl.mem_nhds hu)).mono
        fun _ hv hv' => (hv hv').elim
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ x, v ∈ G.seams.part x → u ∈ G.seams.part x :=
    eventually_all.mpr fun x => stab _ (tile x)
  have h₂ : ∀ᶠ v in 𝓝 u, ∀ x d, G.ClosedSide x d v → G.ClosedSide x d u :=
    eventually_all.mpr fun x => eventually_all.mpr fun d => stab _ (side x d)
  exact h₁.and h₂

theorem disk (hs : G.Simple) (hp : G.bankPairs)
    (fans : ∀ x d, G.inside (G.corner x d) → G.diskFan (G.corner x d))
    (u : G.Point) (hi : G.inside u) : Nonempty (G.sheets.Tiling u Set.univ) := by
  obtain ⟨x,hx⟩ := G.seams.cover u
  by_cases h : ∀ d, 0 < Gap.area (G.site x d) (G.site x (d+1)) (G.seams.pos u)
  · exact G.face_full hx h
  push Not at h
  obtain ⟨d,hd⟩ := h
  have he := le_antisymm hd (G.side_support x d (G.tri_mem hx))
  have hz := G.side_of_zero (G.tri_mem hx) he
  have hn : ¬ G.outside x d := fun ho => hi ⟨x,d,ho,hx,hz⟩
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with hh|hh|hh
  · have eq : u = G.corner x d := G.seams.injective x hx (G.corner_mem _ _) hh
    subst u
    exact G.cone_tiling hs hp hi (fans _ _ hi)
  · have eq : u = G.corner x (d+1) := G.seams.injective x hx (G.corner_mem _ _) hh
    subst u
    exact G.cone_tiling hs hp hi (fans _ _ hi)
  · exact G.open_full hs hp hn ⟨hx,hh⟩

theorem charts (hs : G.Simple) (hp : G.bankPairs)
    (fans : ∀ x d, G.inside (G.corner x d) → G.diskFan (G.corner x d))
    (u : G.Point) (hi : G.inside u) :
    ∃ C : G.sheets.Window u Set.univ, ∀ z ∈ ball (0 : ℂ) C.r, G.inside (C.lift z) := by
  obtain ⟨C⟩ := G.disk hs hp fans u hi
  obtain ⟨W,hw⟩ := C.window.lands (G.incident_near u)
  refine ⟨W,?_⟩
  rintro z hz ⟨x,d,ho,he⟩
  exact hi ⟨x,d,ho,(hw z ⟨hz,mem_univ _⟩).2 x d he⟩

end Plans
end GilbertPollak.Plane
end
end

/-! ## MeshBoundaryCharts -/
section
/-! Half-plane charts on the actual exterior arcs and the ordered
polar chart at each of their common endpoints. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Atlas Metric Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem side_chart {x : G.Index} {d : Fin 3} {u : G.Point}
    (ho : G.outside x d) (hu : G.OpenSide x d u) :
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : G.sheets.Window u {v | 0 ≤ N v}),
      ∀ v ∈ halfDisk N C.r, (G.inside (C.lift v) ↔ 0 < N v) ∧
        (0 < N v → 0 < area (G.site x d) (G.site x (d+1)) (G.sheets.p (C.lift v))) := by
  obtain ⟨C⟩ := G.exposed_half ho hu.1 hu.2
  obtain ⟨W,hw⟩ := C.window.lands (G.incident_near u)
  let N := formAlong (G.site x d) (G.site x (d+1))
  refine ⟨N,G.formAlong_ne x d,W,?_⟩
  intro v hv
  have he : area (G.site x d) (G.site x (d+1)) (G.seams.pos (W.lift v)) = N v := by
    change area _ _ (G.sheets.p (W.lift v)) = _
    rw [W.dev v hv]
    exact along_shift _ _ _ _ (side_zero (openSegment_subset_segment ℝ _ _ hu.2))
  refine ⟨⟨?_,?_⟩,fun h => h.trans_eq he.symm⟩
  · intro hin
    have hn : 0 ≤ N v := hv.2
    refine hn.lt_of_ne ?_
    intro eq
    obtain ⟨y,h₁,h₂⟩ := (G.seams.adjacent u (W.lift v)).mp (W.locality v hv)
    have hxy := G.exposed_single ho hu.1 hu.2 h₁
    subst y
    exact hin ⟨x,d,ho,h₂,G.side_of_zero (G.tri_mem h₂) (he.trans eq.symm)⟩
  · rintro hv' ⟨y,e,_,hy⟩
    have h := (hw v hv).2 y e hy
    have hxy := G.exposed_single ho hu.1 hu.2 h.1
    subst y
    have hed := G.side_index hu.2 h.2
    subst e
    exact hv'.ne' (he.symm.trans (side_zero hy.2))

variable {G}

theorem Rim.collar (A : G.Rim) (w : ↥A.M) (z : G.Point) (hz : z ∈ (A.side w).pts) :
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : G.sheets.Window z {v | 0 ≤ N v}),
      ∀ v ∈ halfDisk N C.r, (G.inside (C.lift v) ↔ 0 < N v) ∧
        (0 < N v → 0 < wedge (G.sheets.p (A.stop w) - G.sheets.p (A.start w))
          (G.sheets.p (C.lift v) - G.sheets.p (A.start w))) := by
  obtain ⟨x,d,ho,hx,hy,hpts,_⟩ := A.side_spec w
  rw [hpts] at hz
  rw [← hx,← hy]
  exact G.side_chart ho hz

def Rim.polar (A : G.Rim) (ha : a ∉ P) (reg : G.Regular) (hs : G.Simple) (hp : G.bankPairs)
    (m : ↥A.M) : G.sheets.FanChart G.inside m
      (A.side (A.start.symm m)).pts (A.side (A.stop.symm m)).pts := by
  apply Classical.choice
  obtain ⟨x,d,hx,hxu,_,hxpts,_⟩ := A.side_spec (A.start.symm m)
  obtain ⟨y,e,hy,_,hyu,hypts,_⟩ := A.side_spec (A.stop.symm m)
  rw [Equiv.apply_symm_apply] at hxu hyu
  rw [hxpts,hypts]
  obtain ⟨C⟩ := G.order_link ha reg hp x y d e m hx hy hxu hyu
  exact C.fan hs hp hx hy

end GilbertPollak.Plane.Plans
end
end

/-! ## GapJoin -/
section
/-! A shared side has the required convex interior portion, identifies
a subtree layout, and supports the two adjacent gap heights. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Rows Atlas Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

private theorem side_interval (hs : G.Simple) (hp : G.bankPairs)
    {x : G.Index} {d : Fin 3} (ho : ¬ G.outside x d) :
    G.sheets.Interval (I := G.inside) {z | G.ClosedSide x d z.val} := by
  refine ⟨⟨G.seams.part x,mem_range_self x,fun _ h => h.1⟩,?_,?_⟩
  · have hm : midpoint ℝ (G.site x d) (G.site x (d+1)) ∈
        openSegment ℝ (G.site x d) (G.site x (d+1)) := midpoint_mem_openSegment _ _
    have ht := G.side_sub x d (openSegment_subset_segment ℝ _ _ hm)
    rw [← G.tile_image] at ht
    obtain ⟨u,hu,he⟩ := ht
    have hu' : G.OpenSide x d u := ⟨hu,show G.sheets.p u ∈ _ by rwa [he]⟩
    exact ⟨⟨u,G.open_inside hs hp ho hu'⟩,hu,openSegment_subset_segment ℝ _ _ hu'.2⟩
  · let p := fun u : {u | G.inside u} => G.sheets.p u
    have he : p '' {z | G.ClosedSide x d z.val} =
        p '' (Subtype.val ⁻¹' G.seams.part x) ∩ segment ℝ (G.site x d) (G.site x (d+1)) := by
      ext z
      constructor
      · rintro ⟨u,⟨hu,hz⟩,rfl⟩
        exact ⟨⟨u,hu,rfl⟩,hz⟩
      · rintro ⟨⟨u,hu,rfl⟩,hz⟩
        exact ⟨u,⟨hu,hz⟩,rfl⟩
    change Convex ℝ (p '' {z | G.ClosedSide x d z.val})
    rw [he]
    exact (G.tile_inside x).2.inter (convex_segment _ _)

theorem shared (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i j : ℕ) (he : R.E i j) :
    G.sheets.Interval (I := G.inside) {u | G.gap i u.val ∧ G.gap j u.val} := by
  obtain ⟨x,y,d,e,_,_,_,_,m,h⟩ := G.shared_side T hf reg he
  simp_rw [h]
  exact G.side_interval (G.simple_of_trace T hf) (G.pairs_of_trace T hf)
    (fun ho => G.outside_free ho y e m)

private theorem param {c d z : ℂ} (h : c ≠ d) (hz : z ∈ segment ℝ c d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ z = c + t • ray c d := by
  rw [segment_eq_image'] at hz
  obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := hz
  refine ⟨s * dist c d,mul_nonneg hs dist_nonneg,
    mul_le_of_le_one_left dist_nonneg hs',?_⟩
  have hn : (↑(dist c d) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  have e : dist c d • ray c d = d - c := by rw [Complex.real_smul,ray,mul_div_cancel₀ _ hn]
  rw [mul_smul,e]

theorem contact (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i j : ℕ) (u : G.Point) (he : R.E i j) (hi : G.gap i u) (hj : G.gap j u) :
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ G.sheets.p u = c + t • ray c d) ∧
      (G.inside u → G.sheets.Supported u {v |
        (G.gap i v → wedge (ray c d) (G.sheets.p v - c) ≤ 0) ∧
        (G.gap j v → 0 ≤ wedge (ray c d) (G.sheets.p v - c))}) := by
  obtain ⟨x,y,d,e,hx,hy,bx,by',m,h⟩ := G.shared_side T hf reg he
  have tx := G.step_of_bank hf bx
  have ty := G.step_of_bank hf by'
  rw [hx] at tx
  rw [hy,← m.1,← m.2.1] at ty
  obtain ⟨F,Q,r,L⟩ := T.layout_of_steps he tx ty
  have hxu := (h u).mp ⟨hi,hj⟩
  have hyu : G.ClosedSide y e u := by
    refine ⟨G.matched_mem m hxu,?_⟩
    rw [← m.1,← m.2.1,segment_symm]
    exact hxu.2
  refine ⟨_,_,F,Q,r,L,param (T.edge_in_tree ty).1 (by rw [segment_symm]; exact hxu.2),?_⟩
  intro hu
  obtain ⟨s,hs,near⟩ := G.incident_near u
  refine ⟨s,hs,?_⟩
  intro v hv hd
  have inc : G.Incident u v := near v hv hd
  constructor
  · rintro ⟨z,hz,hv'⟩
    have e₁ : z.1 = x.1 := Fin.ext (hz.trans hx.symm)
    exact Gap.area_ray_rev (G.bank_support T hf reg bx hxu hu e₁ (inc.1 z hv') (G.tri_mem hv'))
  · rintro ⟨z,hz,hv'⟩
    have e₁ : z.1 = y.1 := Fin.ext (hz.trans hy.symm)
    rw [m.1,m.2.1]
    exact Gap.area_ray (G.bank_support T hf reg by' hyu hu e₁ (inc.1 z hv') (G.tri_mem hv'))

end GilbertPollak.Plane.Plans
end
end
