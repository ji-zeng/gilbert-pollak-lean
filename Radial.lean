import Ends
import FiniteChords

/-!
Boundary charts from finite families of Euclidean sectors.

Different sectors can represent the same developed rays on different
sheets. A point approaching the center only needs to belong to one
sector. Within it the normalized radial parameter is intrinsic distance,
and each developed point has at most one lift.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
open scoped Topology

variable {D : Type*} [MetricSpace D]

/-- A closed cone of directions truncated by an open ball. Its lift
preserves distances on this piece, with the center at a. Interior and
boundary rays retain their status under positive rescaling. -/
structure Sector (A : Atlas D) (a : D) (r : ℝ) where
  K : Set ℂ
  closed : IsClosed K
  zero : 0 ∈ K
  scale : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → t • z ∈ K
  lift : ℂ → D
  center : lift 0 = a
  iso : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ w ∈ ball (0 : ℂ) r ∩ K,
    dist (lift z) (lift w) = dist z w
  dev : ∀ z ∈ ball (0 : ℂ) r ∩ K, A.dev (lift z) = A.dev a + z
  inside : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ t : ℝ, 0 < t →
    t • z ∈ ball (0 : ℂ) r ∩ K → (A.inside (lift (t • z)) ↔ A.inside (lift z))

variable {A : Atlas D} {a : D} {r : ℝ}

namespace Sector

variable (S : A.Sector a r)

def pts : Set D := S.lift '' (ball (0 : ℂ) r ∩ S.K)

theorem injective_dev : InjOn A.dev S.pts := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [S.dev _ hz, S.dev _ hw] at he
  exact congrArg S.lift (add_left_cancel he)

theorem continuous : ContinuousOn S.lift (ball (0 : ℂ) r ∩ S.K) := by
  apply Metric.continuousOn_iff.mpr
  intro z hz ε hε
  refine ⟨ε, hε, ?_⟩
  intro w hw h
  rwa [S.iso w hw z hz]

/-- Extend the ray through an interior point to any smaller common
radius. This also covers the case when the given point lies on a ray
shared by two sectors. -/
theorem radial_segment (ha : ¬ A.inside a) {d : ℝ} (hd : d < r)
    {y : D} (hy : y ∈ S.pts) (hi : A.inside y) :
    ∃ (f : ℝ → D) (v : ℂ), f 0 = a ∧ f (dist y a) = y ∧
      ContinuousOn f (Icc 0 d) ∧ (∀ t ∈ Ioo 0 d, A.inside (f t)) ∧
      (∀ t ∈ Icc 0 d, A.dev (f t) = A.dev a + t • v) := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hz.1)
  have hdist : dist (S.lift z) a = ‖z‖ := by
    have he := S.iso z hz 0 ⟨mem_ball_self hr, S.zero⟩
    rwa [S.center, dist_zero_right] at he
  have hn : 0 < ‖z‖ := by
    rw [← hdist]
    exact dist_pos.mpr (fun he => ha (he ▸ hi))
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let p (t : ℝ) := t • v
  have hmem (t : ℝ) (ht : t ∈ Icc 0 d) : p t ∈ ball (0 : ℂ) r ∩ S.K := by
    refine ⟨?_, S.scale _ (S.scale _ hz.2 _ (inv_nonneg.mpr hn.le)) t ht.1⟩
    unfold p
    rw [mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hd
  have hp : Continuous p := continuous_id.smul continuous_const
  refine ⟨S.lift ∘ p, v, by simp [p, S.center], ?_,
    S.continuous.comp hp.continuousOn (fun t ht => hmem t ht), ?_,
    fun t ht => S.dev _ (hmem t ht)⟩
  · simp only [Function.comp_apply, p, v, hdist, smul_inv_smul₀ hn.ne']
  · intro t ht
    have hscale : (t * ‖z‖⁻¹) • z ∈ ball (0 : ℂ) r ∩ S.K := by
      rw [mul_smul]
      exact hmem _ (Ioo_subset_Icc_self ht)
    have h := (S.inside z hz _ (mul_pos ht.1 (inv_pos.mpr hn)) hscale).mpr hi
    rw [mul_smul] at h
    exact h

end Sector

/-- A common sector radius at this point. Only the union of the lifted
sectors needs to be a neighborhood, which may have a smaller radius. -/
def SectorCover (A : Atlas D) (a : D) : Prop :=
  ∃ r > 0, ∃ F : Set (A.Sector a r), F.Finite ∧ (⋃ S ∈ F, S.pts) ∈ 𝓝 a

/-- The two consequences of a finite sector cover needed for the
envelope and finiteness of the set of possible marked chords. -/
theorem radial_sectors (A : Atlas D) (M : Finset D) (hm : ∀ a ∈ M, ¬ A.inside a)
    (cover : ∀ a, ¬ A.inside a → A.SectorCover a) :
    A.Radial ∧ A.FiniteSectors M := by
  constructor
  · intro x hx
    obtain ⟨r, hr, F, _, hcov⟩ := cover x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    let d := min δ (r / 2)
    have hd : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨d, lt_min hδ (half_pos hr), ?_⟩
    intro y hi hy
    have hball : y ∈ ball x δ := hy.trans_le (min_le_left _ _)
    obtain ⟨S, _, hS⟩ := mem_iUnion₂.mp (hsub hball)
    exact S.radial_segment hx hd hS hi
  · apply A.finiteSectors_of_cover M
    intro x hx
    obtain ⟨r, _, F, hf, hcov⟩ := cover x (hm x hx)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    refine ⟨δ, hδ, Sector.pts '' F, hf.image _, ?_, ?_⟩
    · intro y hy
      obtain ⟨S, hF, hS⟩ := mem_iUnion₂.mp (hsub hy)
      exact ⟨S.pts, mem_image_of_mem _ hF, hS⟩
    · rintro _ ⟨S, _, rfl⟩
      exact S.injective_dev

/-- A straight side chart is a single sector, with its closed inward
half-plane as cone. -/
def SideChart.toSector (C : A.SideChart a) : A.Sector a C.r where
  K := {z | 0 ≤ C.N z}
  closed := isClosed_le continuous_const C.N.continuous
  zero := by simp
  scale := by
    intro z hz t ht
    change 0 ≤ C.N (t • z)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht hz
  lift := C.lift
  center := C.center
  iso := C.iso
  dev := C.dev
  inside := by
    intro z hz t ht ht'
    rw [C.inside _ ht', C.inside _ hz, map_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left ht]

theorem SideChart.sectorCover (C : A.SideChart a) : A.SectorCover a := by
  refine ⟨C.r, C.pos, {C.toSector}, finite_singleton _, ?_⟩
  have he : C.toSector.pts = ball a C.r := C.image
  simpa only [biUnion_singleton, he] using ball_mem_nhds a C.pos

/-- With straight sides already supplied, it suffices to check finite
sector covers only at the marks. -/
theorem StraightSides.radial_sectors {g : D → ℝ} {M : Finset D}
    (sides : A.StraightSides g M) (marks : ∀ x ∈ M, A.SectorCover x) :
    A.Radial ∧ A.FiniteSectors M := by
  apply A.radial_sectors M sides.marks
  intro x hx
  by_cases hm : x ∈ M
  · exact marks x hm
  obtain ⟨C, _, _⟩ := sides.side x hx hm
  exact C.sectorCover

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.Sector.radial_segment
#print axioms GilbertPollak.Plane.Atlas.radial_sectors
#print axioms GilbertPollak.Plane.Atlas.SideChart.sectorCover
#print axioms GilbertPollak.Plane.Atlas.StraightSides.radial_sectors
