import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice

/-!
Local contact in one developed chart of the flat disk.

All linear functionals below are real-linear on the complex plane. A
support through the center c with slope L has height u c + L (z - c).
We only use maximality against perturbations agreeing with u in a
relative neighborhood of each point on the circumference.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak
open Metric Set
open scoped Topology

namespace Contact

/-- On a compact set, a small positive tilt makes a nonnegative function
strictly positive if the tilting function is positive at all zeros. -/
theorem strict_tilt {K : Set ℂ} (hK : IsCompact K) {f g : ℂ → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hn : ∀ z ∈ K, 0 ≤ f z) (hp : ∀ z ∈ K, f z = 0 → 0 < g z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, 0 < f z + ε * g z := by
  by_cases h : K.Nonempty
  · let w (z : ℂ) := (f z + max (g z) 0) / (1 + |g z|)
    have hw : ContinuousOn w K :=
      (hf.add (hg.sup continuousOn_const)).div (continuousOn_const.add hg.abs)
        (fun z _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)))
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hw
    have hpos : 0 < w x := by
      apply div_pos _ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
      rcases (hn x hx).eq_or_lt with he | ht
      · exact add_pos_of_nonneg_of_pos (hn x hx) ((hp x hx he.symm).trans_le (le_max_left _ _))
      · exact add_pos_of_pos_of_nonneg ht (le_max_right _ _)
    refine ⟨w x, hpos, ?_⟩
    intro z hz
    rcases lt_or_ge 0 (g z) with hg' | hg'
    · exact add_pos_of_nonneg_of_pos (hn z hz) (mul_pos hpos hg')
    have hle : w x ≤ (f z + max (g z) 0) / (1 + |g z|) := hmin hz
    rw [max_eq_right hg', add_zero, abs_of_nonpos hg'] at hle
    have hb := (le_div_iff₀ (show 0 < 1 + -g z by linarith)).mp hle
    linarith
  · exact ⟨1, zero_lt_one, fun z hz => (h ⟨z, hz⟩).elim⟩

/-- Every affine plane strictly higher at c meets or overtops u somewhere
on S. Equivalently, no such plane is strictly lower on all of S. -/
def NoRaise (u : ℂ → ℝ) (c : ℂ) (S : Set ℂ) : Prop :=
  ∀ (L : ℂ →L[ℝ] ℝ) (b : ℝ), 0 < b → ∃ z ∈ S, u z ≤ u c + b + L (z - c)

/-- A local replacement in a closed chart disk is admissible if convex,
continuous, and unchanged on a relative neighborhood of its boundary. -/
def MaximalAtCenter (u : ℂ → ℝ) (c : ℂ) (r : ℝ) : Prop :=
  ∀ v : ℂ → ℝ, ConvexOn ℝ (closedBall c r) v → ContinuousOn v (closedBall c r) →
    (∀ z ∈ sphere c r, v =ᶠ[𝓝[closedBall c r] z] u) → v c ≤ u c

variable {u : ℂ → ℝ} {c : ℂ} {r : ℝ}

theorem MaximalAtCenter.noRaise (hmax : MaximalAtCenter u c r)
    (hcv : ConvexOn ℝ (closedBall c r) u) (hu : ContinuousOn u (closedBall c r)) :
    NoRaise u c (sphere c r) := by
  intro L b hb
  by_contra h
  let a (z : ℂ) := L z + (u c + b - L c)
  have ha : ConvexOn ℝ (closedBall c r) a :=
    (L.toLinearMap.convexOn hcv.1).add_const _
  have hc : ContinuousOn a (closedBall c r) :=
    L.continuous.continuousOn.add continuousOn_const
  have he : ∀ z ∈ sphere c r, (u ⊔ a) =ᶠ[𝓝[closedBall c r] z] u := by
    intro z hz
    have hlt : a z < u z := by
      by_contra! hle
      apply h
      refine ⟨z, hz, ?_⟩
      unfold a at hle
      rw [map_sub]
      linarith
    have hmem := sphere_subset_closedBall hz
    exact (Filter.Tendsto.eventually_lt (hc z hmem) (hu z hmem) hlt).mono
      (fun _ hw => sup_eq_left.mpr hw.le)
  have hm := hmax (u ⊔ a) (hcv.sup ha) (hu.sup' hc) he
  have hle : a c ≤ u c := (le_sup_right : a c ≤ u c ⊔ a c).trans hm
  unfold a at hle
  linarith

section Replacement

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- At x the function is represented by a convex function of the
developed coordinates on a neighborhood. -/
def ConvexGerm (p : X → ℂ) (U : X → ℝ) (x : X) : Prop :=
  ∃ (V : Set ℂ) (v : ℂ → ℝ), V ∈ 𝓝 (p x) ∧ ConvexOn ℝ V v ∧
    U =ᶠ[𝓝 x] v ∘ p

/-- U is the greatest continuous locally convex function with its
prescribed data off the interior Ω. -/
structure Envelope (Ω : Set X) (p : X → ℂ) (U : X → ℝ) : Prop where
  continuous : Continuous U
  convex : ∀ x ∈ Ω, ConvexGerm p U x
  greatest : ∀ W : X → ℝ, Continuous W → (∀ x ∈ Ω, ConvexGerm p W x) →
    EqOn W U Ωᶜ → ∀ x, W x ≤ U x

/-- A disk chart needs only a continuous inverse branch e of p on the
closed disk, with open image of the open disk in X. Other sheets above
the same developed positions remain unchanged by the replacement. -/
theorem Envelope.maximal {Ω : Set X} {p : X → ℂ} {U : X → ℝ}
    (env : Envelope Ω p U) (hp : Continuous p) (e : ℂ → X)
    (hr : 0 < r) (he : ContinuousOn e (closedBall c r))
    (hdev : ∀ z ∈ closedBall c r, p (e z) = z)
    (hin : e '' closedBall c r ⊆ Ω) (ho : IsOpen (e '' ball c r)) :
    MaximalAtCenter (U ∘ e) c r := by
  classical
  intro v hv hcont hagree
  let F := e '' closedBall c r
  let O := e '' ball c r
  let W (x : X) := if x ∈ F then v (p x) else U x
  have hclosed : IsClosed F := ((isCompact_closedBall _ _).image_of_continuousOn he).isClosed
  have hoF : O ⊆ F := image_mono ball_subset_closedBall
  have hpO (x : X) (hx : x ∈ O) : p x ∈ ball c r := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [hdev _ (ball_subset_closedBall hz)]
  have heq_in (x : X) (hx : x ∈ O) : W =ᶠ[𝓝 x] v ∘ p := by
    exact (Filter.eventually_mem_set.mpr (ho.mem_nhds hx)).mono
      (fun _ hw => ite_eq_left (hoF hw))
  have heq_out (x : X) (hx : x ∉ O) : W =ᶠ[𝓝 x] U := by
    by_cases hF : x ∈ F
    · obtain ⟨z, hz, rfl⟩ := hF
      have hzs : z ∈ sphere c r :=
        le_antisymm (mem_closedBall.mp hz) (le_of_not_gt fun hlt => hx ⟨z, hlt, rfl⟩)
      have hnear : ∀ᶠ t in 𝓝 (p (e z)), t ∈ closedBall c r → v t = U (e t) := by
        rw [hdev z hz]
        exact eventually_nhdsWithin_iff.mp (hagree z hzs)
      refine ((hp.continuousAt (x := e z)).tendsto.eventually hnear).mono ?_
      intro y hy
      by_cases hyF : y ∈ F
      · unfold W
        rw [ite_eq_left hyF]
        obtain ⟨w, hw, rfl⟩ := hyF
        rw [hdev w hw] at hy ⊢
        exact hy hw
      · exact ite_eq_right hyF
    · exact (Filter.eventually_mem_set.mpr (hclosed.isOpen_compl.mem_nhds hF)).mono
        (fun _ hw => ite_eq_right hw)
  have hc : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ O
    · have hcv := hcont.continuousAt (closedBall_mem_nhds_of_mem (hpO x hx))
      exact (hcv.comp hp.continuousAt).congr (heq_in x hx).symm
    · exact env.continuous.continuousAt.congr (heq_out x hx).symm
  have hl : ∀ x ∈ Ω, ConvexGerm p W x := by
    intro x hx
    by_cases hO : x ∈ O
    · exact ⟨_, v, closedBall_mem_nhds_of_mem (hpO x hO), hv, heq_in x hO⟩
    · obtain ⟨V, w, hV, hw, heq⟩ := env.convex x hx
      exact ⟨V, w, hV, hw, (heq_out x hO).trans heq⟩
  have hb : EqOn W U Ωᶜ := by
    intro x hx
    exact ite_eq_right (fun h => hx (hin h))
  have h := env.greatest W hc hl hb (e c)
  have hcc : c ∈ closedBall c r := mem_closedBall_self hr.le
  unfold W at h
  rw [ite_eq_left (show e c ∈ F from mem_image_of_mem _ hcc), hdev c hcc] at h
  exact h

end Replacement

/-- A support at the center forces a contact on S in every closed
tangential half-space of every supporting hyperplane of the contacts.
This version works for any compact test set S. -/
theorem contact_on_support {S : Set ℂ} (hS : IsCompact S)
    (hu : ContinuousOn u S) (h : NoRaise u c S)
    (L N T : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ S, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ S, u z = u c + L (z - c) → 0 ≤ N (z - c)) :
    ∃ z ∈ S, u z = u c + L (z - c) ∧ N (z - c) = 0 ∧ T (z - c) ≤ 0 := by
  by_contra hmiss
  let f (z : ℂ) := u z - (u c + L (z - c))
  let K := {z ∈ S | f z = 0}
  have hsub : K ⊆ S := fun _ hz => hz.1
  have hcont (M : ℂ →L[ℝ] ℝ) : Continuous (fun z => M (z - c)) :=
    M.continuous.comp (continuous_id.sub continuous_const)
  have hf : ContinuousOn f S := hu.sub (continuousOn_const.add (hcont L).continuousOn)
  have hk : IsCompact K :=
    hS.of_isClosed_subset (hS.isClosed.isClosed_eq hf continuousOn_const) hsub
  have hn' : ∀ z ∈ K, 0 ≤ N (z - c) :=
    fun z hz => hn z hz.1 (sub_eq_zero.mp hz.2)
  have ht : ∀ z ∈ K, N (z - c) = 0 → 0 < T (z - c) := by
    intro z hz he
    exact lt_of_not_ge (fun hle => hmiss ⟨z, hz.1, sub_eq_zero.mp hz.2, he, hle⟩)
  obtain ⟨ε, _, hε⟩ := strict_tilt hk (hcont N).continuousOn (hcont T).continuousOn hn' ht
  let M := N + ε • T
  have hpos : ∀ z ∈ S, f z = 0 → 0 < M (z - c) := fun z hz he => hε z ⟨hz, he⟩
  obtain ⟨δ, _, hδ⟩ := strict_tilt hS hf (hcont M).continuousOn
    (fun z hz => sub_nonneg.mpr (hl z hz)) hpos
  let w (z : ℂ) := f z + δ * M (z - c)
  have hw : ContinuousOn w S := hf.add (continuousOn_const.mul (hcont M).continuousOn)
  obtain ⟨y, hy, _⟩ := h 0 1 zero_lt_one
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨y, hy⟩ hw
  obtain ⟨z, hz, hle⟩ := h (L - δ • M) (w x / 2) (half_pos (hδ x hx))
  have hlower : w x ≤ f z + δ * M (z - c) := hmin hz
  have hxp : 0 < w x := hδ x hx
  change u z ≤ u c + w x / 2 + (L (z - c) - δ * M (z - c)) at hle
  unfold f at hlower
  linarith

/-- Coordinates in units of the nonzero radius vector q. -/
def normal (q : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ q⁻¹)

def tangent (q : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ q⁻¹)

variable {q : ℂ}

private theorem axis_point (hq : q ≠ 0) {z : ℂ} (hz : z ∈ sphere c ‖q‖)
    (hi : normal q (z - c) = 0) :
    z = c + tangent q (z - c) • q ∧ |tangent q (z - c)| = 1 := by
  let x := q⁻¹ * (z - c)
  change x.im = 0 at hi
  have he : (x.re : ℂ) = x := by simpa [hi] using Complex.re_add_im x
  have hd : ‖z - c‖ = ‖q‖ := by simpa [mem_sphere, dist_eq_norm] using hz
  change z = c + x.re • q ∧ |x.re| = 1
  constructor
  · rw [Complex.real_smul, he]
    change z = c + q⁻¹ * (z - c) * q
    rw [mul_comm _ q, mul_inv_cancel_left₀ hq, add_sub_cancel]
  · have hn : ‖x‖ = 1 := by
      unfold x
      rw [norm_mul, norm_inv, hd, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he, hn]

/-- Both antipodes are forced, using only data on the circumference and
the prohibition on raising the center by a tilted affine plane. -/
theorem antipodal_contacts (hq : q ≠ 0)
    (hu : ContinuousOn u (sphere c ‖q‖)) (h : NoRaise u c (sphere c ‖q‖))
    (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ sphere c ‖q‖, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ sphere c ‖q‖, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) :
    u (c - q) = u c + L (c - q - c) ∧ u (c + q) = u c + L (c + q - c) := by
  have hit := fun T => contact_on_support (isCompact_sphere _ _) hu h L (normal q) T hl hn
  constructor
  · obtain ⟨z, hz, he, hi, ht⟩ := hit (tangent q)
    obtain ⟨hcoord, hnorm⟩ := axis_point hq hz hi
    rw [abs_of_nonpos ht] at hnorm
    have hx : tangent q (z - c) = -1 := by linarith
    rw [hx, neg_one_smul, ← sub_eq_add_neg] at hcoord
    rwa [hcoord] at he
  · obtain ⟨z, hz, he, hi, ht⟩ := hit (-tangent q)
    obtain ⟨hcoord, hnorm⟩ := axis_point hq hz hi
    change -tangent q (z - c) ≤ 0 at ht
    rw [abs_of_nonneg (neg_nonpos.mp ht)] at hnorm
    rw [hnorm, one_smul] at hcoord
    rwa [hcoord] at he

/-- The gap to a lower support is convex, hence zero all along the
segment joining any two contact points. -/
theorem contact_segment {D : Set ℂ} (hcv : ConvexOn ℝ D u) (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ D, u c + L (z - c) ≤ u z)
    {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hex : u x = u c + L (x - c)) (hey : u y = u c + L (y - c)) :
    ∀ z ∈ segment ℝ x y, u z = u c + L (z - c) := by
  let a (z : ℂ) := L z + (u c - L c)
  have he (z : ℂ) : u c + L (z - c) = a z := by
    unfold a
    rw [map_sub]
    linarith
  have ha : ConcaveOn ℝ D a := (L.toLinearMap.concaveOn hcv.1).add_const _
  intro z hz
  have hle : u z - a z ≤ max (u x - a x) (u y - a y) :=
    (hcv.sub ha).le_on_segment hx hy hz
  rw [← he, ← he, ← he, hex, hey, sub_self, sub_self, max_self] at hle
  exact le_antisymm (sub_nonpos.mp hle) (hl z (hcv.1.segment_subset hx hy hz))

/-- The local contact diameter lemma. The contact set with a lower
support lies on one side of the line c + ℝq. If the function admits
no local convex raising at c, its whole diameter lies in contact. -/
theorem diameter (hq : q ≠ 0) (hmax : MaximalAtCenter u c ‖q‖)
    (hcv : ConvexOn ℝ (closedBall c ‖q‖) u) (hu : ContinuousOn u (closedBall c ‖q‖))
    (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ closedBall c ‖q‖, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ sphere c ‖q‖, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) :
    ∀ z ∈ segment ℝ (c - q) (c + q), u z = u c + L (z - c) := by
  obtain ⟨hm, hp⟩ := antipodal_contacts hq (hu.mono sphere_subset_closedBall)
    (hmax.noRaise hcv hu) L (fun z hz => hl z (sphere_subset_closedBall hz)) hn
  have hx : c - q ∈ closedBall c ‖q‖ := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  have hy : c + q ∈ closedBall c ‖q‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact contact_segment hcv L hl hx hy hm hp

/-- A convex function on a closed disk of positive radius has a lower
support at its center. Separate the center of the graph from the open
strict epigraph and use continuity only to reach the boundary. -/
theorem supporting_plane (hr : 0 < r)
    (hcv : ConvexOn ℝ (closedBall c r) u) (hu : ContinuousOn u (closedBall c r)) :
    ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ closedBall c r, u c + L (z - c) ≤ u z := by
  let E := {p : ℂ × ℝ | p.1 ∈ ball c r ∧ u p.1 < p.2}
  have hc : Convex ℝ E :=
    (hcv.subset ball_subset_closedBall (convex_ball _ _)).convex_strict_epigraph
  have ho : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hB : {w : ℂ × ℝ | w.1 ∈ ball c r} ∈ 𝓝 p :=
      (isOpen_ball.preimage continuous_fst).mem_nhds hp.1
    have hat := hu.continuousAt (closedBall_mem_nhds_of_mem hp.1)
    have hlt : ∀ᶠ w : ℂ × ℝ in 𝓝 p, u w.1 < w.2 :=
      (hat.comp continuousAt_fst).eventually_lt continuousAt_snd hp.2
    exact Filter.inter_mem hB hlt
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open hc ho
    (show (c, u c) ∉ E from fun he => (lt_irrefl _ he.2))
  let m := F (0, 1)
  let P := F.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have he (z : ℂ) (t : ℝ) : F (z, t) = P z + t * m := by
    have eq : (z, t) = ((z, 0) : ℂ × ℝ) + t • ((0, 1) : ℂ × ℝ) := by
      ext <;> simp
    rw [eq, map_add, map_smul]
    rfl
  have hm : 0 < m := by
    have h := hF (c, u c + 1) ⟨mem_ball_self hr, lt_add_one _⟩
    rw [he, he] at h
    linarith
  let L : ℂ →L[ℝ] ℝ := (-m⁻¹) • P
  have hs : ∀ z ∈ ball c r, u c + L (z - c) ≤ u z := by
    intro z hz
    by_contra! hlt
    have h := hF (z, u c + L (z - c)) ⟨hz, hlt⟩
    rw [he, he, add_mul] at h
    have heq : L (z - c) * m = -(P z - P c) := by
      change (-m⁻¹ * P (z - c)) * m = _
      rw [map_sub, mul_comm (-m⁻¹), mul_assoc, neg_mul, inv_mul_cancel₀ hm.ne', mul_neg_one]
    rw [heq] at h
    linarith
  have hclosed : IsClosed {z ∈ closedBall c r | u c + L (z - c) ≤ u z} :=
    isClosed_closedBall.isClosed_le
      (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn hu
  have hin : ball c r ⊆ {z ∈ closedBall c r | u c + L (z - c) ≤ u z} :=
    fun z hz => ⟨ball_subset_closedBall hz, hs z hz⟩
  have hcl := closure_minimal hin hclosed
  rw [closure_ball c hr.ne'] at hcl
  exact ⟨L, fun z hz => (hcl hz).2⟩

/-- Express a real-linear functional using the oriented imaginary
coordinate. This makes the direction compact after normalization. -/
private theorem as_im (F : ℂ →L[ℝ] ℝ) :
    ∃ v : ℂ, ∀ z, (v * z).im = F z := by
  refine ⟨(F Complex.I : ℂ) + (F 1 : ℂ) * Complex.I, ?_⟩
  intro z
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have hF := congrArg F he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hF
  rw [← hF]
  simp [Complex.mul_im, Complex.mul_re, mul_comm, add_comm]

/-- Every boundary point of a closed convex set in the plane admits a
supporting direction. This covers contact sets of empty interior too. -/
theorem supporting_line {K : Set ℂ} (hK : IsClosed K) (hcv : Convex ℝ K)
    (hc : c ∈ K) (hb : c ∉ interior K) (hr : 0 < r) :
    ∃ q : ℂ, ‖q‖ = r ∧ ∀ z ∈ K, 0 ≤ normal q (z - c) := by
  let B := sphere (0 : ℂ) 1
  let A := {p : ℂ × B | ∀ z ∈ K, 0 ≤ (p.2.val * (z - p.1)).im}
  have ha : IsClosed A := by
    simp only [A, ofPred_forall]
    refine isClosed_iInter (fun z => isClosed_iInter (fun _ => ?_))
    exact isClosed_le continuous_const (Complex.continuous_im.comp
      ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.sub continuous_fst)))
  have hs : Kᶜ ⊆ Prod.fst '' A := by
    intro x hx
    obtain ⟨F, b, hxb, hbF⟩ := geometric_hahn_banach_point_closed hcv hK hx
    obtain ⟨v, hv⟩ := as_im F
    have hpos (z : ℂ) (hz : z ∈ K) : 0 < (v * (z - x)).im := by
      rw [hv, map_sub]
      exact sub_pos.mpr (hxb.trans (hbF z hz))
    have hv0 : v ≠ 0 := by
      intro he
      simpa [he] using hpos c hc
    let n := ‖v‖⁻¹ • v
    have hn : n ∈ B := by
      change dist n 0 = 1
      rw [dist_zero_right, show n = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    refine ⟨(x, ⟨n, hn⟩), ?_, rfl⟩
    intro z hz
    change 0 ≤ (n * (z - x)).im
    unfold n
    rw [smul_mul_assoc, Complex.smul_im, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (hpos z hz).le
  have hcl := closure_minimal hs (isClosedMap_fst_of_compactSpace A ha)
  rw [closure_compl] at hcl
  obtain ⟨⟨x, ⟨n, hn⟩⟩, hA, hx⟩ := hcl hb
  change x = c at hx
  subst x
  have hn1 : ‖n‖ = 1 := by simpa [B, mem_sphere] using hn
  refine ⟨(r : ℂ) * n⁻¹, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_inv, hn1,
      inv_one, mul_one]
  · intro z hz
    have hzn : 0 ≤ (n * (z - c)).im := hA z hz
    change 0 ≤ (((r : ℂ) * n⁻¹)⁻¹ * (z - c)).im
    rw [mul_inv, inv_inv, mul_assoc, ← Complex.ofReal_inv, ← Complex.real_smul,
      Complex.smul_im, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) hzn

/-- Local affinity is expressed on an ordinary open neighborhood of z. -/
def AffineNear (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ A : ℂ →L[ℝ] ℝ, ∀ᶠ y in 𝓝 z, u y = u z + A (y - z)

/-- At an interior contact point, affinity on a neighborhood would force
the whole neighborhood into the contact set. Use opposite points of
that neighborhood to get both inequalities. -/
theorem affine_contact_interior {D : Set ℂ} {z : ℂ}
    (L : ℂ →L[ℝ] ℝ) (hl : ∀ y ∈ D, u c + L (y - c) ≤ u y)
    (hz : D ∈ 𝓝 z) (he : u z = u c + L (z - c)) (ha : AffineNear u z) :
    z ∈ interior {y ∈ D | u y = u c + L (y - c)} := by
  obtain ⟨A, hA⟩ := ha
  have hh : ∀ᶠ y in 𝓝 z, y ∈ D ∧ u y = u z + A (y - z) :=
    (Filter.eventually_mem_set.mpr hz).and hA
  have hm : Filter.Tendsto (fun y => z + (z - y)) (𝓝 z) (𝓝 z) := by
    have hc : Continuous (fun y : ℂ => z + (z - y)) :=
      continuous_const.add (continuous_const.sub continuous_id)
    simpa using hc.continuousAt (x := z) |>.tendsto
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (hh.and (hm.eventually hh)) ?_
  rintro y ⟨⟨hy, h1⟩, ⟨hy', h2⟩⟩
  refine ⟨hy, le_antisymm ?_ (hl y hy)⟩
  have h3 := hl _ hy'
  simp only [map_sub, map_add] at h1 h2 h3 he ⊢
  linarith

private theorem supporting_line_excludes_interior {K : Set ℂ} {z : ℂ}
    (hq : q ≠ 0) (hn : ∀ w ∈ K, 0 ≤ normal q (w - c))
    (hz : normal q (z - c) = 0) : z ∉ interior K := by
  have hnz : normal q ≠ 0 := by
    have hI : normal q (q * Complex.I) = 1 := by
      change (q⁻¹ * (q * Complex.I)).im = 1
      rw [inv_mul_cancel_left₀ hq, Complex.I_im]
    intro he
    rw [he] at hI
    exact zero_ne_one hI
  have hs : normal q '' interior K ⊆ Ici (normal q c) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hn w (interior_subset hw)
    rwa [map_sub, sub_nonneg] at hw'
  have him := interior_maximal hs ((normal q).isOpenMap_of_ne_zero hnz _ isOpen_interior)
  rw [interior_Ici] at him
  intro hi
  have hlt : normal q c < normal q z := him (mem_image_of_mem _ hi)
  rw [map_sub, sub_eq_zero] at hz
  exact hlt.ne hz.symm

/-- Full local propagation at a nonaffine point. Neither a supporting
plane nor a supporting line is assumed. The contact diameter is
nonaffine at every point in the open disk. -/
theorem nonaffine_diameter (hr : 0 < r)
    (hmax : MaximalAtCenter u c r) (hcv : ConvexOn ℝ (closedBall c r) u)
    (hu : ContinuousOn u (closedBall c r)) (hna : ¬ AffineNear u c) :
    ∃ (q : ℂ) (L : ℂ →L[ℝ] ℝ), ‖q‖ = r ∧
      (∀ z ∈ closedBall c r, u c + L (z - c) ≤ u z) ∧
      (∀ z ∈ closedBall c r, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) ∧
      ∀ z ∈ segment ℝ (c - q) (c + q), u z = u c + L (z - c) ∧
        (z ∈ ball c r → ¬ AffineNear u z) := by
  obtain ⟨L, hl⟩ := supporting_plane hr hcv hu
  let K := {z ∈ closedBall c r | u z = u c + L (z - c)}
  have hk : IsClosed K := isClosed_closedBall.isClosed_eq hu
    (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn
  have hkc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    exact ⟨hcv.1 hx.1 hy.1 ha hb hab,
      contact_segment hcv L hl hx.1 hy.1 hx.2 hy.2 _ ⟨a, b, ha, hb, hab, rfl⟩⟩
  have hc : c ∈ K := ⟨mem_closedBall_self hr.le, by simp⟩
  have hb : c ∉ interior K := by
    intro hint
    exact hna ⟨L, (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hint)).mono
      (fun z hz => hz.2)⟩
  obtain ⟨q, hqr, hn⟩ := supporting_line hk hkc hc hb hr
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hqr.trans_ne hr.ne')
  refine ⟨q, L, hqr, hl, (fun z hz he => hn z ⟨hz, he⟩), ?_⟩
  subst r
  have hd := diameter hq hmax hcv hu L hl (fun z hz he => hn z ⟨sphere_subset_closedBall hz, he⟩)
  intro z hz
  refine ⟨hd z hz, ?_⟩
  intro hzo ha
  have hi : z ∈ interior K :=
    affine_contact_interior L hl (closedBall_mem_nhds_of_mem hzo) (hd z hz) ha
  have hq0 : normal q q = 0 := by
    change (q⁻¹ * q).im = 0
    rw [inv_mul_cancel₀ hq, Complex.one_im]
  have hline : normal q (z - c) = 0 := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hq0, add_zero, sub_zero]
    rw [← add_mul, hab, one_mul, sub_self]
  exact supporting_line_excludes_interior hq hn hline hi

private theorem line_segment {s t : ℝ} (c d : ℂ) (ht : |t| ≤ s) :
    c + t • d ∈ segment ℝ (c - s • d) (c + s • d) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ :=
    Icc_subset_segment (show t ∈ Icc (-s) s from abs_le.mp ht)
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [sub_eq_add_neg, ← neg_smul, smul_add, smul_add, add_add_add_comm, ← add_smul,
      hab, one_smul, smul_smul, smul_smul, ← add_smul]
  rw [smul_eq_mul, smul_eq_mul] at he
  rw [he]

private theorem parallel_radius {d : ℂ} (hd : ‖d‖ = 1) (hr : 0 < r)
    (hqr : ‖q‖ = r) (hn : normal q d = 0) : r • d = q ∨ r • d = -q := by
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hqr.trans_ne hr.ne')
  have hz : r • d ∈ sphere (0 : ℂ) ‖q‖ := by
    rw [mem_sphere, dist_zero_right, norm_smul, hd, Real.norm_of_nonneg hr.le, mul_one, hqr]
  have hi : normal q (r • d - 0) = 0 := by rw [sub_zero, map_smul, hn, smul_zero]
  obtain ⟨he, he'⟩ := axis_point hq hz hi
  rw [zero_add] at he
  rcases le_total 0 (tangent q (r • d - 0)) with h | h
  · rw [abs_of_nonneg h] at he'
    rw [he', one_smul] at he
    exact .inl he
  · rw [abs_of_nonpos h] at he'
    have hm : tangent q (r • d - 0) = -1 := by linarith
    rw [hm, neg_one_smul] at he
    exact .inr he

/-- Continuation in a new chart. Two points of a short straight contact
segment suffice to force the same direction and scalar slope on the
entire diameter, even if a different support plane is chosen here. -/
theorem extend_contact (hr : 0 < r)
    (hmax : MaximalAtCenter u c r) (hcv : ConvexOn ℝ (closedBall c r) u)
    (hu : ContinuousOn u (closedBall c r)) (hna : ¬ AffineNear u c)
    {d : ℂ} (hd : ‖d‖ = 1) {s m : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hm : u (c - s • d) = u c - s * m) (hp : u (c + s • d) = u c + s * m) :
    ∀ t : ℝ, |t| ≤ r → u (c + t • d) = u c + t * m ∧
      (|t| < r → ¬ AffineNear u (c + t • d)) := by
  obtain ⟨p, L, hpr, hl, hn, hseg⟩ := nonaffine_diameter hr hmax hcv hu hna
  have hx : c - s • d ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
        norm_smul, hd, Real.norm_of_nonneg hs.le, mul_one]
    exact hsr
  have hy : c + s • d ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hd,
        Real.norm_of_nonneg hs.le, mul_one]
    exact hsr
  have hL : L d = m := by
    have h1 := hl _ hx
    have h2 := hl _ hy
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hm, hp] at h1 h2
    exact mul_left_cancel₀ hs.ne' (show s * L d = s * m by linarith)
  have he1 : u (c - s • d) = u c + L (c - s • d - c) := by
    simp only [hm, map_sub, map_smul, smul_eq_mul, hL]
    linarith
  have he2 : u (c + s • d) = u c + L (c + s • d - c) := by
    rw [hp, add_sub_cancel_left, map_smul, smul_eq_mul, hL]
  have hN : normal p d = 0 := by
    have h1 := hn _ hx he1
    have h2 := hn _ hy he2
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    exact (mul_eq_zero.mp (show s * normal p d = 0 by linarith)).resolve_left hs.ne'
  intro t ht
  have hz := line_segment c d ht
  have hline : c + t • d ∈ segment ℝ (c - p) (c + p) := by
    rcases parallel_radius hd hr hpr hN with he | he
    · rwa [he] at hz
    · rwa [he, sub_neg_eq_add, ← sub_eq_add_neg, segment_symm] at hz
  obtain ⟨he, ha⟩ := hseg _ hline
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, hL] at he
  refine ⟨he, fun hlt => ha ?_⟩
  rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_eq_abs]

/-- Local evidence along an arclength-parametrized straight line. The
function f records the values along the line and P records failure of
local affinity in two dimensions. Different chart centers may use
different copies of the plane. No global embedding is required. -/
structure LineChart (f : ℝ → ℝ) (P : ℝ → Prop) (x : ℝ) where
  u : ℂ → ℝ
  c : ℂ
  d : ℂ
  unit : ‖d‖ = 1
  r : ℝ
  positive : 0 < r
  convex : ConvexOn ℝ (closedBall c r) u
  continuous : ContinuousOn u (closedBall c r)
  maximal : ∀ y s, 0 < s → closedBall y s ⊆ closedBall c r → MaximalAtCenter u y s
  trace : ∀ t, |t - x| < r → f t = u (c + (t - x) • d)
  nonaffine : ∀ t, |t - x| < r → (P t ↔ ¬ AffineNear u (c + (t - x) • d))

variable {f : ℝ → ℝ} {P : ℝ → Prop} {x b m : ℝ}

/-- The uniform-radius argument. At a limit of straight contact
intervals, use a single chart about the limit, then a smaller
disk centered at a nearby point of one interval. -/
theorem LineChart.at_limit (A : LineChart f P x)
    (hx : x ∈ closure (interior {t : ℝ | f t = b + t * m ∧ P t})) :
    x ∈ interior {t : ℝ | f t = b + t * m ∧ P t} := by
  let R := A.r / 2
  have hR : 0 < R := half_pos A.positive
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx R hR
  have hdist : |y - x| < R := by rwa [dist_comm, Real.dist_eq] at hxy
  let Y := A.c + (y - x) • A.d
  have hsub : closedBall Y R ⊆ closedBall A.c A.r := by
    apply closedBall_subset_closedBall'
    unfold Y
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, A.unit, mul_one, Real.norm_eq_abs]
    unfold R at *
    linarith
  have local_data (t : ℝ) (ht : |t| < R) :
      f (y + t) = A.u (Y + t • A.d) ∧ (P (y + t) ↔ ¬ AffineNear A.u (Y + t • A.d)) := by
    have hlt : |y + t - x| < A.r := by
      rw [show y + t - x = (y - x) + t by linarith]
      refine (abs_add_le _ _).trans_lt ?_
      unfold R at *
      linarith
    have he : Y + t • A.d = A.c + (y + t - x) • A.d := by
      unfold Y
      rw [add_assoc, ← add_smul, show y - x + t = y + t - x by linarith]
    rw [he]
    exact ⟨A.trace _ hlt, A.nonaffine _ hlt⟩
  have hy' := interior_subset hy
  change f y = b + y * m ∧ P y at hy'
  have h0 := local_data 0 (by simpa using hR)
  simp only [add_zero, zero_smul] at h0
  have he0 : A.u Y = b + y * m := h0.1.symm.trans hy'.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hsR, hsε⟩ := lt_min_iff.mp hs'
  have he (t : ℝ) (ht : |t| ≤ s) : A.u (Y + t • A.d) = A.u Y + t * m := by
    have hin : y + t ∈ ball y ε := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact ht.trans_lt hsε
    have hh : f (y + t) = b + (y + t) * m := (hball hin).1
    rw [← (local_data t (ht.trans_lt hsR)).1, hh, he0, add_mul, add_assoc]
  have hm : A.u (Y - s • A.d) = A.u Y - s * m := by
    simpa [sub_eq_add_neg] using he (-s) (by rw [abs_neg, abs_of_pos hs])
  have hp := he s (by rw [abs_of_pos hs])
  have hext := extend_contact hR (A.maximal Y R hR hsub)
    (A.convex.subset hsub (convex_closedBall _ _)) (A.continuous.mono hsub)
    (h0.2.mp hy'.2) A.unit hs hsR.le hm hp
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (isOpen_ball.mem_nhds (show x ∈ ball y R from hxy)) ?_
  intro z hz
  have ht : |z - y| < R := by rwa [mem_ball, Real.dist_eq] at hz
  obtain ⟨hvalue, hP⟩ := local_data _ ht
  rw [add_sub_cancel] at hvalue hP
  obtain ⟨heq, hna⟩ := hext _ ht.le
  refine ⟨?_, hP.mpr (hna ht)⟩
  rw [hvalue, heq, he0, sub_mul]
  linarith

/-- A nonaffine straight contact interval propagates through the entire
connected parameter domain. This is the continuation step in the open
disk, with chart data only along the line being followed. -/
theorem propagate {I : Set ℝ} (hI : IsPreconnected I)
    (charts : ∀ x ∈ I, Nonempty (LineChart f P x))
    (start : ∃ t ∈ I, ∀ᶠ s in 𝓝 t, f s = b + s * m ∧ P s) :
    ∀ x ∈ I, f x = b + x * m ∧ P x := by
  let S := {t : ℝ | f t = b + t * m ∧ P t}
  obtain ⟨t, ht, hnear⟩ := start
  have hne : (I ∩ interior S).Nonempty :=
    ⟨t, ht, mem_interior_iff_mem_nhds.mpr hnear⟩
  have hcl : closure (interior S) ∩ I ⊆ interior S := by
    intro x hx
    obtain ⟨A⟩ := charts x hx.2
    exact A.at_limit hx.1
  have hsub := hI.subset_of_closure_inter_subset isOpen_interior hne hcl
  intro x hx
  have h := interior_subset (hsub hx)
  exact h

end Contact
end GilbertPollak
#print axioms GilbertPollak.Contact.Envelope.maximal
#print axioms GilbertPollak.Contact.MaximalAtCenter.noRaise
#print axioms GilbertPollak.Contact.contact_on_support

#print axioms GilbertPollak.Contact.antipodal_contacts
#print axioms GilbertPollak.Contact.diameter

#print axioms GilbertPollak.Contact.supporting_plane

#print axioms GilbertPollak.Contact.supporting_line

#print axioms GilbertPollak.Contact.nonaffine_diameter

#print axioms GilbertPollak.Contact.extend_contact

#print axioms GilbertPollak.Contact.propagate
