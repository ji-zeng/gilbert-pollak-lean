import ConeTiling
import MeshBoundary
import MeshFaces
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
#print axioms GilbertPollak.Plane.Plans.incident_near
#print axioms GilbertPollak.Plane.Plans.charts
