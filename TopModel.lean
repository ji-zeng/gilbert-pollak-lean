import LocalModel
import Polar
import Perimeter
import Tiles
import GP

/-!
Topology-only realization data. A gap is a union of finitely many
compact tiles, each having an injective development onto a convex
set. The chart and incidence conditions are local. This file converts
such data to a capped layout once a compatible metric has been chosen.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Topology Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}

/-- Ordinary sides of the boundary, with the inward half-plane on the left. -/
structure TopSide {D : Type} [TopologicalSpace D] (p : D → ℂ) (inside : D → Prop)
    (a b : D) where
  pts : Set D
  connected : IsConnected pts
  ends : a ∈ closure pts ∧ b ∈ closure pts
  disjoint : ∀ z ∈ pts, ¬ inside z
  collar : ∀ z ∈ pts, HalfCharts p inside a b z

structure TopModel (R : Reciprocal a b P l) (D : Type) [TopologicalSpace D] where
  p : D → ℂ
  continuous : Continuous p
  inside : D → Prop
  charts : PlaneCharts p inside
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i, IsClosed {x | gap i x}
  tiles : Set (Set D)
  fin : tiles.Finite
  cover : ∀ x, ∃ T ∈ tiles, x ∈ T
  tile : ∀ T ∈ tiles, IsCompact T ∧ Set.InjOn p T ∧ Convex ℝ (p '' T) ∧
    ∃ i, ∀ x ∈ T, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ p x = c + t • ray c d) ∧
      (inside x → ∀ᶠ y in 𝓝 x,
        (gap i y → wedge (ray c d) (p y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (p y - c)))
  M : Finset D
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  side : ∀ w, TopSide p inside (start w) (stop w)
  unmarked : ∀ w z, z ∈ (side w).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (side w).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (side w).pts → ∀ i, gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i) (original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  polar : ∀ m : ↥M, Polar p inside m (side (start.symm m)).pts (side (stop.symm m)).pts

variable {R : Reciprocal a b P l} [MetricSpace D]
namespace TopModel
variable (H : TopModel R D) (h : Preserves H.p)
  (hray : ∀ (r : ℝ), 0 < r → ∀ f : ℝ → D, ContinuousOn f (Set.Icc 0 r) →
    ∀ v : ℂ, ‖v‖ = 1 → (∀ t ∈ Set.Icc 0 r, H.p (f t) = H.p (f 0) + t • v) →
      dist (f r) (f 0) = r)

def atlas (h : Preserves H.p) : Atlas D := H.charts.atlas H.continuous h

def banks : Banks R (H.atlas h) where
  gap := H.gap
  finite := H.finite
  closed := H.closed
  cover := by
    intro x
    obtain ⟨T,ht,hx⟩ := H.cover x
    obtain ⟨i,hi⟩ := (H.tile T ht).2.2.2
    exact ⟨i,hi x hx⟩
  meet := H.meet
  contact := by
    intro i j x he hi hj
    obtain ⟨c,d,F,Q,r,L,ht,hn⟩ := H.contact i j x he hi hj
    exact ⟨c,d,F,Q,r,L,ht,fun hx => Metric.eventually_nhds_iff.mp (hn hx)⟩

def rim : Rim (H.banks h) H.M :=
  ⟨H.boundary,H.terminal,H.original,H.sites⟩

def arc (w : ↥H.M) : (H.atlas h).Arc (H.start w) (H.stop w) where
  side := (H.side w).pts
  connected := (H.side w).connected
  ends := (H.side w).ends
  disjoint := (H.side w).disjoint
  collar := fun z hz => HalfCharts.collar (A := H.atlas h) h ((H.side w).collar z hz)

include hray in
theorem perimeter : Nonempty (Perimeter (H.rim h) (↥H.M)) :=
  ⟨⟨H.start,H.stop,H.arc h,H.unmarked,H.outer,H.label,H.unique,H.walk,
    fun m => Polar.corner (H.atlas h) (H.polar m) hray⟩⟩

theorem tiled : (H.banks h).Tiled := ⟨H.tiles,H.fin,H.cover,H.tile⟩

include h hray in
theorem cap (hc : IsPreconnected {x | H.inside x}) (lift : CircleLift {x | H.inside x}) :
    HasCap R := by
  obtain ⟨per⟩ := H.perimeter h hray
  have rad : (H.atlas h).Radial := by
    intro x hx
    by_cases hm : x ∈ H.M
    · exact Polar.radial _ (H.polar ⟨x,hm⟩) hray
    obtain ⟨C,_⟩ := per.sides.side x hx hm
    obtain ⟨r, hr, F, _, hcov⟩ := C.sectorCover
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    let d := min δ (r / 2)
    have hd : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨d,lt_min hδ (half_pos hr),?_⟩
    intro y hi hy
    have hball : y ∈ Metric.ball x δ := hy.trans_le (min_le_left _ _)
    obtain ⟨S, _, hS⟩ := Set.mem_iUnion₂.mp (hsub hball)
    exact S.radial_segment hx hd hS hi
  exact ⟨D,_,(H.tiled h).compactSpace,H.atlas h,⟨⟨H.banks h,H.M,H.rim h,
    (H.tiled h).sectors,rad,(H.tiled h).finiteSectors H.M,per.sides,
    (per.ofLift hc lift).cutting⟩⟩⟩

end TopModel
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.TopModel.banks
#print axioms GilbertPollak.Plane.TopModel.perimeter
#print axioms GilbertPollak.Plane.TopModel.cap

namespace GilbertPollak.Plane
open Set Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- Every boundary point is approached by interior points along a ray,
either in a polar sector at a mark or in a half-disk on a side. -/
theorem TopModel.connected {D : Type} [TopologicalSpace D] {R : Reciprocal a b P l}
    (H : TopModel R D) (hc : IsConnected {x | H.inside x}) : ConnectedSpace D := by
  have hd : closure {x | H.inside x} = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hi : H.inside x
    · exact subset_closure hi
    by_cases hm : x ∈ H.M
    · let C := H.polar ⟨x, hm⟩
      have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have ht' := Ioo_subset_Icc_self ht
      have hc0 : C.f 0 (1 / 2) = x := C.center _ ht'
      have h0 : (0 : ℝ) ∈ closure (Ioc 0 C.r) := by
        rw [closure_Ioc C.pos.ne]
        exact ⟨le_rfl, C.pos.le⟩
      rw [← hc0]
      exact ((C.ray _ ht' 0 ⟨le_rfl, C.pos.le⟩).mono Ioc_subset_Icc_self).mem_closure
        h0 (fun s hs => C.inward s hs _ ht)
    obtain ⟨w, hw⟩ := H.outer x hi hm
    obtain ⟨N, hn, C, hC⟩ := (H.side w).collar x hw
    have hv : ∃ v, 0 < N v := by
      by_contra! h
      apply hn
      ext v
      exact le_antisymm (h v) (by simpa using h (-v))
    obtain ⟨v, hv⟩ := hv
    have h0 : (0 : ℂ) ∈ closure {z | 0 < N z} := by
      have ht : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
      have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      have hpos : MapsTo (fun t : ℝ => t • v) (Ioi 0) {z | 0 < N z} := by
        intro t ht
        change 0 < N (t • v)
        rw [map_smul, smul_eq_mul]
        exact mul_pos ht hv
      simpa only [zero_smul] using hpos.closure_of_continuousOn hline.continuousOn ht
    have hz : (0 : ℂ) ∈ closure (ball 0 C.r ∩ {z | 0 < N z}) :=
      isOpen_ball.inter_closure ⟨mem_ball_self C.pos, h0⟩
    have hsub : ball (0 : ℂ) C.r ∩ {z | 0 < N z} ⊆ Atlas.halfDisk N C.r :=
      fun z hz => ⟨hz.1, (show 0 < N z from hz.2).le⟩
    rw [← C.center]
    exact ((C.cont 0 ⟨mem_ball_self C.pos, (map_zero N).ge⟩).mono hsub).mem_closure hz
      (fun z hz => (hC z (hsub hz)).1.mpr hz.2)
  exact connectedSpace_iff_univ.mpr (hd ▸ hc.closure)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.TopModel.connected
