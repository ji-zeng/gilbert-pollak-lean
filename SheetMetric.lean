import Atlas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
A compatible metric on a finite union of compact convex sheets.

The distance between two points is the infimum of upper bounds on
the developed diameters of preconnected sets joining the points.
Taking unions gives the triangle inequality. Every lifted straight
segment is isometric for this distance, even across several sheets.

For compatibility with the topology, the finite union of all tiles
through a point is a compact neighborhood in which no other point
develops to the center. This separates small joining sets from the
outside, without requiring the development to be globally injective.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric

namespace Sheet
variable {D : Type} [TopologicalSpace D] (p : D → ℂ)

private def bounds (x y : D) : Set ℝ :=
  {r | ∃ S : Set D, IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧
    ∀ a ∈ S, ∀ b ∈ S, dist (p a) (p b) ≤ r}

private def width (x y : D) : ℝ := sInf (bounds p x y)

private theorem bounded_below (x y : D) : BddBelow (bounds p x y) := by
  refine ⟨dist (p x) (p y), ?_⟩
  rintro r ⟨S, _, hx, hy, h⟩
  exact h x hx y hy

private theorem reverse_width (x y : D) : width p x y = width p y x := by
  have he : bounds p x y = bounds p y x := by
    ext r
    constructor <;> rintro ⟨S, hp, hx, hy, hb⟩ <;> exact ⟨S, hp, hy, hx, hb⟩
  unfold width
  rw [he]

private theorem combine {x y z : D} {r s : ℝ}
    (hr : r ∈ bounds p x y) (hs : s ∈ bounds p y z) : r + s ∈ bounds p x z := by
  obtain ⟨S, hc, hx, hy, hS⟩ := hr
  obtain ⟨T, hd, hy', hz, hT⟩ := hs
  have hr₀ := dist_nonneg.trans (hS x hx y hy)
  have hs₀ := dist_nonneg.trans (hT y hy' z hz)
  refine ⟨S ∪ T, hc.union y hy hy' hd, .inl hx, .inr hz, ?_⟩
  rintro a (ha | ha) b (hb | hb)
  · exact (hS a ha b hb).trans (le_add_of_nonneg_right hs₀)
  · exact (dist_triangle _ (p y) _).trans (add_le_add (hS a ha y hy) (hT y hy' b hb))
  · rw [dist_comm]
    exact (dist_triangle _ (p y) _).trans (add_le_add (hS b hb y hy) (hT y hy' a ha))
  · exact (hT a ha b hb).trans (le_add_of_nonneg_left hr₀)

private theorem segment_control {z w a b : ℂ}
    (ha : a ∈ segment ℝ z w) (hb : b ∈ segment ℝ z w) :
    dist a b ≤ dist z w := by
  let r := dist z w
  have h₁ : b ∈ closedBall z r :=
    (convex_closedBall z r).segment_subset (mem_closedBall_self dist_nonneg)
      (mem_closedBall.mpr (dist_comm w z).le) hb
  have h₂ : b ∈ closedBall w r :=
    (convex_closedBall w r).segment_subset (mem_closedBall.mpr le_rfl)
      (mem_closedBall_self dist_nonneg) hb
  have hz : z ∈ closedBall b r := mem_closedBall.mpr ((dist_comm _ _).trans_le h₁)
  have hw : w ∈ closedBall b r := mem_closedBall.mpr ((dist_comm _ _).trans_le h₂)
  exact mem_closedBall.mp ((convex_closedBall b r).segment_subset hz hw ha)

private theorem upper {x y : D} {S : Set D} (hc : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S) (hseg : ∀ a ∈ S, p a ∈ segment ℝ (p x) (p y)) :
    width p x y ≤ dist (p x) (p y) := by
  apply csInf_le (bounded_below p x y)
  exact ⟨S, hc, hx, hy, fun a ha b hb => segment_control (hseg a ha) (hseg b hb)⟩

/-- In a compact tile the development is a closed embedding. The
inverse image in the tile of the straight segment is preconnected. -/
private theorem tile_upper (hp : Continuous p) {T : Set D} (ht : IsCompact T)
    (hi : InjOn p T) (hv : Convex ℝ (p '' T)) {x y : D} (hx : x ∈ T) (hy : y ∈ T) :
    width p x y ≤ dist (p x) (p y) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ht
  let q : T → ℂ := fun a => p a.val
  have hq : Continuous q := hp.comp continuous_subtype_val
  have hqi : Function.Injective q := fun a b he => Subtype.ext (hi a.property b.property he)
  let I := segment ℝ (p x) (p y)
  have hsub : I ⊆ range q := by
    intro z hz
    obtain ⟨a, ha, he⟩ :=
      hv.segment_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hz
    exact ⟨⟨a, ha⟩, he⟩
  have hpc : IsPreconnected (q ⁻¹' I) :=
    (convex_segment _ _).isPreconnected.preimage_of_isClosedMap hqi hq.isClosedMap hsub
  apply upper p (hpc.image Subtype.val continuous_subtype_val.continuousOn)
    ⟨⟨x, hx⟩, left_mem_segment ℝ _ _, rfl⟩ ⟨⟨y, hy⟩, right_mem_segment ℝ _ _, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ha

variable [CompactSpace D] [ConnectedSpace D]

private theorem available (hp : Continuous p) (x y : D) : (bounds p x y).Nonempty := by
  have hb := (isCompact_univ.image hp).isBounded
  refine ⟨Metric.diam (p '' univ), univ, isPreconnected_univ, mem_univ _, mem_univ _, ?_⟩
  intro a ha b hb'
  exact dist_le_diam_of_mem hb (mem_image_of_mem p ha) (mem_image_of_mem p hb')

private theorem lower (hp : Continuous p) (x y : D) : dist (p x) (p y) ≤ width p x y := by
  apply le_csInf (available p hp x y)
  rintro r ⟨S, _, hx, hy, h⟩
  exact h x hx y hy

private theorem width_self (hp : Continuous p) (x : D) : width p x x = 0 := by
  apply le_antisymm
  · apply csInf_le (bounded_below p x x)
    refine ⟨{x}, isPreconnected_singleton, rfl, rfl, ?_⟩
    rintro a rfl b rfl
    exact (dist_self _).le
  · exact dist_nonneg.trans (lower p hp x x)

private theorem triangle (hp : Continuous p) (x y z : D) :
    width p x z ≤ width p x y + width p y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (available p hp x y)
  intro r hr
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (available p hp y z)
  intro s hs
  rw [sub_le_iff_le_add']
  exact csInf_le (bounded_below p x z) (combine p hr hs)

private theorem straight (hp : Continuous p) (I : Set ℂ) (hc : Convex ℝ I)
    (f : ℂ → D) (hf : ContinuousOn f I) (he : ∀ z ∈ I, p (f z) = z)
    (z : ℂ) (hz : z ∈ I) (w : ℂ) (hw : w ∈ I) : width p (f z) (f w) = dist z w := by
  have hs := hc.segment_subset hz hw
  have hi := (convex_segment z w).isPreconnected.image f (hf.mono hs)
  have h := upper p hi (mem_image_of_mem _ (left_mem_segment ℝ _ _))
    (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  rw [he z hz, he w hw] at h
  apply le_antisymm (h ?_)
  · simpa only [he z hz, he w hw] using lower p hp (f z) (f w)
  · rintro _ ⟨a, ha, rfl⟩
    rwa [he a (hs ha)]

variable [T2Space D]

omit [CompactSpace D] [ConnectedSpace D] in
/-- Every point has a compact neighborhood in which each point shares
at least one tile with the center. The other tiles have closed union. -/
private theorem tile_star (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T) (hc : ∀ T ∈ F, IsCompact T) (x : D) :
    ∃ C : Set D, IsCompact C ∧ x ∈ interior C ∧
      ∀ y ∈ C, ∃ T ∈ F, x ∈ T ∧ y ∈ T := by
  let C := ⋃₀ {T ∈ F | x ∈ T}
  let B := ⋃₀ {T ∈ F | x ∉ T}
  have hC : IsCompact C :=
    (hf.sep (fun T => x ∈ T)).isCompact_sUnion (fun T h => hc T h.1)
  have hB : IsCompact B :=
    (hf.sep (fun T => x ∉ T)).isCompact_sUnion (fun T h => hc T h.1)
  have hx : x ∈ Bᶜ := by
    rintro ⟨T, ⟨_, h⟩, ht⟩
    exact h ht
  have hsub : Bᶜ ⊆ C := by
    intro y hy
    obtain ⟨T, ht, hyt⟩ := covers y
    have hxt : x ∈ T := by
      by_contra hn
      exact hy ⟨T, ⟨ht, hn⟩, hyt⟩
    exact ⟨T, ⟨ht, hxt⟩, hyt⟩
  refine ⟨C, hC, interior_maximal hsub hB.isClosed.isOpen_compl hx, ?_⟩
  rintro y ⟨T, ⟨ht, hxt⟩, hyt⟩
  exact ⟨T, ht, hxt, hyt⟩

/-- Small developed diameter forces the entire joining set to remain
in a prescribed neighborhood. Conversely, points near the center can
be joined to it by a segment in one of the incident tiles. -/
private theorem topology (hp : Continuous p) (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T)
    (tiles : ∀ T ∈ F, IsCompact T ∧ InjOn p T ∧ Convex ℝ (p '' T)) (s : Set D) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, width p x y < ε → y ∈ s := by
  have star := tile_star F hf covers (fun T h => (tiles T h).1)
  constructor
  · intro hs x hx
    obtain ⟨C, hc, hxc, htiles⟩ := star x
    let V := interior C ∩ s
    have hv : IsOpen V := isOpen_interior.inter hs
    have hxv : x ∈ V := ⟨hxc, hx⟩
    have hclosed : IsClosed (p '' (C ∩ Vᶜ)) :=
      ((hc.inter_right hv.isClosed_compl).image hp).isClosed
    have hmiss : p x ∈ (p '' (C ∩ Vᶜ))ᶜ := by
      rintro ⟨y, ⟨hyc, hyv⟩, he⟩
      obtain ⟨T, ht, hxt, hyt⟩ := htiles y hyc
      have heq : y = x := (tiles T ht).2.1 hyt hxt he
      exact hyv (heq.symm ▸ hxv)
    obtain ⟨ε, hε, hsmall⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (p x) hmiss
    refine ⟨ε, hε, ?_⟩
    intro y hy
    obtain ⟨r, ⟨S, hpc, hxS, hyS, hb⟩, hr⟩ :=
      exists_lt_of_csInf_lt (available p hp x y) hy
    have hpart : S ⊆ V ∪ Cᶜ := by
      intro z hz
      by_cases hzv : z ∈ V
      · exact .inl hzv
      refine .inr ?_
      intro hzc
      have hm : p z ∈ ball (p x) ε := (hb z hz x hxS).trans_lt hr
      exact hsmall hm ⟨z, ⟨hzc, hzv⟩, rfl⟩
    have hd : Disjoint V Cᶜ := disjoint_left.mpr fun _ h h' => h' (interior_subset h.1)
    have stay := hpc.subset_left_of_subset_union hv hc.isClosed.isOpen_compl hd hpart
      ⟨x, hxS, hxv⟩
    exact (stay hyS).2
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨C, _, hxc, htiles⟩ := star x
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    have near : IsOpen (interior C ∩ p ⁻¹' ball (p x) ε) :=
      isOpen_interior.inter (isOpen_ball.preimage hp)
    refine Filter.mem_of_superset (near.mem_nhds ⟨hxc, mem_ball_self hε⟩) ?_
    intro y hy
    obtain ⟨T, ht, hxt, hyt⟩ := htiles y (interior_subset hy.1)
    obtain ⟨hc, hi, hv⟩ := tiles T ht
    apply hsub
    have hdist : dist (p y) (p x) < ε := hy.2
    rw [dist_comm] at hdist
    exact (tile_upper p hp hc hi hv hxt hyt).trans_lt hdist

end Sheet

/-- A finite compact convex tile cover of a connected Hausdorff space
gives a compatible metric which is noncontracting relative to the
development and isometric on every continuous lift of a convex set. -/
theorem sheet_metric {D : Type} [t : TopologicalSpace D] [T2Space D] [ConnectedSpace D]
    (p : D → ℂ) (hp : Continuous p) (F : Set (Set D)) (hf : F.Finite)
    (covers : ∀ x, ∃ T ∈ F, x ∈ T)
    (tiles : ∀ T ∈ F, IsCompact T ∧ InjOn p T ∧ Convex ℝ (p '' T)) :
    ∃ m : MetricSpace D, m.toUniformSpace.toTopologicalSpace = t ∧
      (letI := m
       (∀ x y, dist (p x) (p y) ≤ dist x y) ∧
       ∀ I : Set ℂ, Convex ℝ I → ∀ f : ℂ → D, ContinuousOn f I →
         (∀ z ∈ I, p (f z) = z) → ∀ z ∈ I, ∀ w ∈ I, dist (f z) (f w) = dist z w) := by
  have hcompact : IsCompact (univ : Set D) := by
    have he : ⋃₀ F = univ := eq_univ_of_forall (fun x => covers x)
    rw [← he]
    exact hf.isCompact_sUnion (fun T h => (tiles T h).1)
  let _ : CompactSpace D := isCompact_univ_iff.mp hcompact
  have hop := Sheet.topology p hp F hf covers tiles
  have separate (x y : D) (he : Sheet.width p x y = 0) : x = y := by
    by_contra hn
    have hx : x ∈ ({y} : Set D)ᶜ := hn
    obtain ⟨ε, hε, hball⟩ := (hop _).mp isClosed_singleton.isOpen_compl x hx
    exact (hball y (he.trans_lt hε)) rfl
  let m := MetricSpace.ofDistTopology (Sheet.width p) (Sheet.width_self p hp)
    (Sheet.reverse_width p) (Sheet.triangle p hp) hop separate
  exact ⟨m, rfl, Sheet.lower p hp, Sheet.straight p hp⟩

/-- The lift property of the constructed metric also gives the
intrinsic radius of a straight unit-speed ray given in real parameters. -/
theorem sheet_ray {D : Type} [MetricSpace D] (p : D → ℂ)
    (straight : ∀ I : Set ℂ, Convex ℝ I → ∀ f : ℂ → D, ContinuousOn f I →
      (∀ z ∈ I, p (f z) = z) → ∀ z ∈ I, ∀ w ∈ I, dist (f z) (f w) = dist z w)
    (r : ℝ) (hr : 0 < r) (f : ℝ → D) (hf : ContinuousOn f (Icc 0 r))
    (v : ℂ) (hv : ‖v‖ = 1)
    (hs : ∀ t ∈ Icc 0 r, p (f t) = p (f 0) + t • v) :
    dist (f r) (f 0) = r := by
  let s (t : ℝ) := p (f 0) + t • v
  let q (z : ℂ) := dist z (p (f 0))
  let I := s '' Icc 0 r
  have hq (t : ℝ) (ht : t ∈ Icc 0 r) : q (s t) = t := by
    unfold q s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
  have hcv : Convex ℝ I := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • w, convex_Icc (0 : ℝ) r hu hw ha hb hab, ?_⟩
    unfold s
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
      smul_smul, smul_smul, ← add_smul, smul_eq_mul, smul_eq_mul]
  have hmaps : MapsTo q I (Icc 0 r) := by
    rintro _ ⟨t, ht, rfl⟩
    rwa [hq t ht]
  have hdev : ∀ z ∈ I, p ((f ∘ q) z) = z := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Function.comp_apply, hq t ht]
    exact hs t ht
  have hc : Continuous q := continuous_id.dist continuous_const
  have hr' : r ∈ Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, hr.le⟩
  have he := straight I hcv (f ∘ q) (hf.comp hc.continuousOn hmaps) hdev
    (s r) (mem_image_of_mem _ hr') (s 0) (mem_image_of_mem _ h₀)
  rw [Function.comp_apply, Function.comp_apply, hq r hr', hq 0 h₀,
    show s 0 = p (f 0) by simp [s]] at he
  exact he.trans (hq r hr')

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.sheet_metric
#print axioms GilbertPollak.Plane.sheet_ray
