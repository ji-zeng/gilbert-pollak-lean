import Sheets
import Polar

/-!
Polar sectors on finitely many sheets. A ray stays in one tile, and
the angles on each tile form a closed set. These conditions give the
two continuities of a polar sector in the induced topology.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Filter
open scoped Topology

/-- Local data at a corner before putting a topology on the sheets. -/
structure FanChart {D : Type} (B : Sheets D) (inside : D → Prop)
    (x : D) (F G : Set D) where
  r : ℝ
  pos : 0 < r
  u : ℝ → ℂ
  unit : ∀ t ∈ Ioo (0 : ℝ) 1, ‖u t‖ = 1
  f : ℝ → ℝ → D
  center : ∀ t ∈ Icc (0 : ℝ) 1, f 0 t = x
  dev : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc (0 : ℝ) 1, B.p (f s t) = B.p x + s • u t
  ray : ∀ t ∈ Icc (0 : ℝ) 1, ∃ T ∈ B.tiles, ∀ s ∈ Icc 0 r, f s t ∈ T
  cont : ContinuousOn u (Icc 0 1)
  closed : ∀ s ∈ Ioc 0 r, ∀ T ∈ B.tiles, IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ f s t ∈ T}
  simple : ∀ s ∈ Ioc 0 r, InjOn (f s) (Icc 0 1)
  first : ∀ s ∈ Ioc 0 r, f s 0 ∈ F
  last : ∀ s ∈ Ioc 0 r, f s 1 ∈ G
  inward : ∀ s ∈ Ioc 0 r, ∀ t ∈ Ioo (0 : ℝ) 1, inside (f s t)
  orientation : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ w in 𝓝 t, w ∈ Ioo (0 : ℝ) 1 →
    (t < w → 0 < wedge (u t) (u w)) ∧ (w < t → wedge (u t) (u w) < 0)
  covers : B.Supported x {y | inside y → ∃ s ∈ Ioc 0 r, ∃ t ∈ Ioo (0 : ℝ) 1, f s t = y}

variable {D : Type} [t : TopologicalSpace D] {B : Sheets D}

/-- Continuity of a lift into a compact tile follows by testing closed
sets in that tile after developing them into the plane. -/
private theorem continuous_tile (h : B.Induced t) {T : Set D} (hT : T ∈ B.tiles)
    {S : Set ℝ} {f : ℝ → D} (hf : MapsTo f S T) (hg : ContinuousOn (B.p ∘ f) S) :
    ContinuousOn f S := by
  apply continuousOn_iff_isClosed.mpr
  intro U hU
  have hc := (((h.2.2.1 T hT).inter_right hU).image h.2.1).isClosed
  obtain ⟨V, hV, he⟩ := continuousOn_iff_isClosed.mp hg _ hc
  refine ⟨V, hV, ?_⟩
  rw [← he]
  ext z
  constructor
  · intro hz
    exact ⟨⟨f z, ⟨hf hz.2, hz.1⟩, rfl⟩, hz.2⟩
  · rintro ⟨⟨w, ⟨hw, hw'⟩, heq⟩, hz⟩
    have eq : w = f z := B.injective T hT hw (hf hz) heq
    exact ⟨show f z ∈ U from eq ▸ hw', hz⟩

theorem FanChart.polar {inside : D → Prop} {x : D} {F G : Set D}
    (c : B.FanChart inside x F G) (h : B.Induced t) : Nonempty (Polar B.p inside x F G) := by
  refine ⟨⟨c.r, c.pos, c.u, c.unit, c.f, c.center, c.dev, ?_, ?_, c.simple, c.first,
    c.last, c.inward, c.orientation, (h.2.2.2 _ _).mpr c.covers⟩⟩
  · intro a ha
    obtain ⟨T, hT, hmem⟩ := c.ray a ha
    refine continuous_tile h hT (fun s hs => hmem s hs) ?_
    have hc : Continuous (fun s : ℝ => B.p x + s • c.u a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousOn.congr (fun s hs => c.dev s hs a ha)
  · intro s hs
    let _ : Fintype B.tiles := B.fin.fintype
    let J (T : ↥B.tiles) := {a | a ∈ Icc (0 : ℝ) 1 ∧ c.f s a ∈ T.val}
    have cover : Icc (0 : ℝ) 1 ⊆ ⋃ T, J T := by
      intro a ha
      obtain ⟨T, hT, hm⟩ := B.cover (c.f s a)
      exact mem_iUnion.mpr ⟨⟨T, hT⟩, ha, hm⟩
    have hc : ContinuousOn (fun a => B.p x + s • c.u a) (Icc 0 1) :=
      continuousOn_const.add (c.cont.const_smul s)
    refine ContinuousOn.mono ((locallyFinite_of_finite J).continuousOn_iUnion
      (fun T => c.closed s hs T.val T.property) ?_) cover
    intro T
    refine continuous_tile h T.property (fun _ ha => ha.2) ?_
    exact hc.congr_mono (fun a ha => c.dev s ⟨hs.1.le, hs.2⟩ a ha.1) (fun _ ha => ha.1)

end GilbertPollak.Plane.Sheets
#print axioms GilbertPollak.Plane.Sheets.FanChart.polar
