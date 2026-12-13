import Pieces
import FiniteChords

/-!
A finite cover by compact convex tiles gives the one-sided gap intervals
needed for line sweeps. On each tile the inverse of development is
continuous. Uniqueness of interior lifts forces the straight trace
between any two interior visits to that tile to remain in it. At a
boundary point only closure and continuity are used.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric

variable {D : Type} [MetricSpace D] {A : Atlas D}
  {a b : ℂ} {P : Finset ℂ} {l : ℝ} {R : Reciprocal a b P l}

/-- Tiles may overlap. Each develops injectively to a convex subset of
the plane and belongs to one of the original closed gaps. -/
def Banks.Tiled (B : Banks R A) : Prop :=
  ∃ F : Set (Set D), F.Finite ∧ (∀ x, ∃ T ∈ F, x ∈ T) ∧
    ∀ T ∈ F, IsCompact T ∧ Set.InjOn A.dev T ∧ Convex ℝ (A.dev '' T) ∧
      ∃ i, ∀ x ∈ T, B.gap i x

namespace Banks.Tiled
variable {B : Banks R A} {x : D} {v : ℂ} {T : Set D}

theorem compactSpace (h : B.Tiled) : CompactSpace D := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  have he : ⋃₀ F = univ := eq_univ_of_forall (fun z => cover z)
  have hc := hf.isCompact_sUnion (fun U hU => (tiles U hU).1)
  rw [he] at hc
  exact ⟨hc⟩

theorem finiteSectors (h : B.Tiled) (M : Finset D) : A.FiniteSectors M := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  apply A.finiteSectors_of_cover M
  intro y _
  exact ⟨1, zero_lt_one, F, hf, fun z _ => cover z, fun U hU => (tiles U hU).2.1⟩

/-- On the developed image of a compact injective tile the preimage
of a closed set under the inverse is the image of a compact subset. -/
private theorem inverse_continuous [Nonempty D]
    (hc : IsCompact T) (hi : InjOn A.dev T) :
    ContinuousOn (Function.invFunOn A.dev T) (A.dev '' T) := by
  apply continuousOn_iff_isClosed.mpr
  intro U hU
  refine ⟨A.dev '' (T ∩ U), ((hc.inter_right hU).image A.continuous).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem hz, h⟩, Function.invFunOn_eq hz⟩, hz⟩
  · rintro ⟨⟨w, ⟨hw, hw'⟩, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hw]

private theorem line_continuous (L : A.Line x v) :
    ContinuousOn L.move (Icc L.lo L.hi) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε, hε, ?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst
  exact (L.length s hs t ht).trans_lt hst

/-- The straightened segment between two visits lies in the developed
tile by convexity. This step only concerns the image in the plane. -/
private theorem image_segment (L : A.Line x v) (cv : Convex ℝ (A.dev '' T))
    {s t : ℝ} (hs : s ∈ Icc L.lo L.hi) (ht : t ∈ Icc L.lo L.hi)
    (hsT : L.move s ∈ T) (htT : L.move t ∈ T) :
    MapsTo (A.dev ∘ L.move) (Icc s t) (A.dev '' T) := by
  intro u hu
  obtain ⟨c, d, hc, hd, hcd, h⟩ := Icc_subset_segment hu
  have hmem := cv (mem_image_of_mem A.dev hsT) (mem_image_of_mem A.dev htT) hc hd hcd
  rw [L.straight _ hs, L.straight _ ht, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hcd, one_smul, smul_smul, smul_smul, ← add_smul] at hmem
  rw [smul_eq_mul, smul_eq_mul] at h
  change A.dev (L.move u) ∈ A.dev '' T
  rw [L.straight _ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩]
  rwa [h] at hmem

/-- Along an open straight trace, the parameters in one tile form an
interval. The first lift stays inside the disk, so uniqueness applies
even if the lift through the inverse tile could meet its boundary. -/
private theorem tile_interval (L : A.Line x v) (hc : IsCompact T)
    (hi : InjOn A.dev T) (cv : Convex ℝ (A.dev '' T))
    {m n : ℝ} (hm : L.lo ≤ m) (hn : n ≤ L.hi) :
    OrdConnected (Ioo m n ∩ L.move ⁻¹' T) := by
  let _ : Nonempty D := ⟨x⟩
  rw [ordConnected_iff]
  intro s hs t ht hst
  have sub : Icc s t ⊆ Ioo m n :=
    fun _ hu => ⟨hs.1.1.trans_le hu.1, hu.2.trans_lt ht.1.2⟩
  have inside (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Ioo L.lo L.hi :=
    ⟨hm.trans_lt (sub hu).1, (sub hu).2.trans_le hn⟩
  have sub' : Icc s t ⊆ Icc L.lo L.hi := fun u hu => Ioo_subset_Icc_self (inside u hu)
  have hs' : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht' : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have maps := image_segment L cv (sub' hs') (sub' ht') hs.2 ht.2
  let q := Function.invFunOn A.dev T ∘ (A.dev ∘ L.move)
  have cp := (line_continuous L).mono sub'
  have cq : ContinuousOn q (Icc s t) :=
    (inverse_continuous hc hi).comp (A.continuous.comp_continuousOn cp) maps
  have he : EqOn L.move q (Icc s t) := by
    refine A.lifts_eqOn isPreconnected_Icc cp cq ?_ ?_ hs' ?_
    · intro u hu
      exact L.interior _ (inside u hu).1 (inside u hu).2
    · intro u hu
      exact (Function.invFunOn_eq (maps hu)).symm
    · exact (hi.leftInvOn_invFunOn hs.2).symm
  intro u hu
  refine ⟨sub hu, ?_⟩
  change L.move u ∈ T
  rw [he hu]
  exact Function.invFunOn_mem (maps hu)

/-- On a nonempty open subinterval, every point of its closure is
approached through a single tile. Its parameter interval is connected,
as is the closure of that interval. Both ends are therefore included. -/
private theorem interval_to (h : B.Tiled) (L : A.Line x v) {m n t : ℝ}
    (hm : L.lo ≤ m) (hn : n ≤ L.hi) (hmn : m < n) (ht : t ∈ Icc m n) :
    ∃ s ∈ Ioo m n, ∃ i, ∀ u ∈ Icc s t ∪ Icc t s, B.gap i (L.move u) := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  let trace (U : Set D) := Ioo m n ∩ L.move ⁻¹' U
  have hsub : Ioo m n ⊆ ⋃ U ∈ F, trace U := by
    intro u hu
    obtain ⟨U, hU, hmem⟩ := cover (L.move u)
    exact mem_iUnion₂.mpr ⟨U, hU, hu, hmem⟩
  have ht' : t ∈ closure (Ioo m n) := by rwa [closure_Ioo hmn.ne]
  have near := closure_mono hsub ht'
  rw [hf.closure_biUnion trace] at near
  obtain ⟨U, hU, htu⟩ := mem_iUnion₂.mp near
  obtain ⟨hc, hi, cv, i, gap⟩ := tiles U hU
  obtain ⟨s, hs⟩ := closure_nonempty_iff.mp (show (closure (trace U)).Nonempty from ⟨t, htu⟩)
  have interval : OrdConnected (closure (trace U)) :=
    isPreconnected_iff_ordConnected.mp (tile_interval L hc hi cv hm hn).isPreconnected.closure
  have keep : closure (trace U) ⊆ Icc L.lo L.hi ∩ L.move ⁻¹' U := by
    refine closure_minimal ?_
      ((line_continuous L).preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed)
    exact fun _ hu => ⟨⟨hm.trans hu.1.1.le, hu.1.2.le.trans hn⟩, hu.2⟩
  refine ⟨s, hs.1, i, ?_⟩
  intro u hu
  have hu' : u ∈ closure (trace U) := by
    rcases hu with hu | hu
    · exact interval.out (subset_closure hs) htu hu
    · exact interval.out htu (subset_closure hs) hu
  exact gap _ (keep hu').2

/-- Take a short sector on each side of the parameter. At an endpoint
only the value at that endpoint is required on the missing side. -/
theorem sectors (h : B.Tiled) : B.Sectors := by
  intro x _ v _ L t hlo hhi
  have left : ∃ d > 0, ∃ i, ∀ u, L.lo ≤ u → t-d < u → u ≤ t → B.gap i (L.move u) := by
    rcases hlo.eq_or_lt with he | ht
    · obtain ⟨i, hi⟩ := B.cover (L.move t)
      refine ⟨1, zero_lt_one, i, ?_⟩
      intro u hu _ hut
      rwa [show u = t by linarith]
    · obtain ⟨s, hs, i, seg⟩ := interval_to h L le_rfl hhi ht (show t ∈ Icc L.lo t from ⟨hlo, le_rfl⟩)
      refine ⟨t-s, sub_pos.mpr hs.2, i, ?_⟩
      intro u _ hu hut
      exact seg u (Or.inl ⟨by linarith, hut⟩)
  have right : ∃ d > 0, ∃ j, ∀ u, u ≤ L.hi → t ≤ u → u < t+d → B.gap j (L.move u) := by
    rcases hhi.eq_or_lt with he | ht
    · obtain ⟨j, hj⟩ := B.cover (L.move t)
      refine ⟨1, zero_lt_one, j, ?_⟩
      intro u hu htu _
      rwa [show u = t by linarith]
    · obtain ⟨s, hs, j, seg⟩ := interval_to h L hlo le_rfl ht (show t ∈ Icc t L.hi from ⟨le_rfl, hhi⟩)
      refine ⟨s-t, sub_pos.mpr hs.1, j, ?_⟩
      intro u _ htu hu
      exact seg u (Or.inr ⟨htu, by linarith⟩)
  obtain ⟨d, hd, i, hL⟩ := left
  obtain ⟨e, he, j, hR⟩ := right
  refine ⟨min d e, lt_min hd he, i, j, ?_, ?_⟩
  · intro u hu hs ht
    exact hL u hu (by linarith [min_le_left d e]) ht
  · intro u hu ht hs
    exact hR u hu ht (by linarith [min_le_right d e])

end Banks.Tiled
end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Banks.Tiled.compactSpace
#print axioms GilbertPollak.Plane.Banks.Tiled.finiteSectors
#print axioms GilbertPollak.Plane.Banks.Tiled.sectors
