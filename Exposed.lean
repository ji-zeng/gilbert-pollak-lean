import Sheets
import TopModel

/-! A straight free edge belongs to one closed triangle. Its open
interval is intrinsically connected with both endpoints in its closure. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Metric
variable {D : Type}

/-- An exposed edge parametrized by an affine segment. -/
structure Edge (B : Sheets D) (a b : D) where
  f : ℝ → D
  start : f 0 = a
  stop : f 1 = b
  tile : ∃ T ∈ B.tiles, ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ T
  formula : ∀ t ∈ Icc (0 : ℝ) 1, B.p (f t) = B.p a + t • (B.p b - B.p a)

namespace Edge
variable {B : Sheets D} {a b : D} (L : B.Edge a b)

def pts : Set D := L.f '' Ioo 0 1

variable [t : TopologicalSpace D] (h : B.Induced t)
include h

theorem cont : ContinuousOn L.f (Icc 0 1) := by
  obtain ⟨T,ht,ht'⟩ := L.tile
  have hc : ContinuousOn (B.p ∘ L.f) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn.congr L.formula
  intro u hu
  rw [ContinuousWithinAt,Filter.tendsto_def]
  intro U hU
  obtain ⟨r, hr, h⟩ := (h.2.2.2 _ _).mp hU
  filter_upwards [(hc u hu).tendsto (ball_mem_nhds _ hr), self_mem_nhdsWithin] with v hv hv'
  exact h _ ⟨T,ht,ht' u hu,ht' v hv'⟩ hv

theorem connected : IsConnected L.pts :=
  (isConnected_Ioo zero_lt_one).image L.f ((L.cont h).mono Ioo_subset_Icc_self)

theorem ends : a ∈ closure L.pts ∧ b ∈ closure L.pts := by
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : L.f u ∈ closure L.pts := by
    apply (((L.cont h) u hu).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo zero_ne_one]
  simpa only [L.start,L.stop] using
    And.intro (he 0 ⟨le_rfl,zero_le_one⟩) (he 1 ⟨zero_le_one,le_rfl⟩)

end Edge
end GilbertPollak.Plane.Sheets
#print axioms GilbertPollak.Plane.Sheets.Edge.connected
#print axioms GilbertPollak.Plane.Sheets.Edge.ends
