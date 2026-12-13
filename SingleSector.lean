import MeshBase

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
#print axioms GilbertPollak.Plane.Plans.single_sector
