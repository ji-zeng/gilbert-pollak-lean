import MeshLocal
import MeshLink
import MeshOrderLink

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
#print axioms GilbertPollak.Plane.Plans.Rim.collar
#print axioms GilbertPollak.Plane.Plans.Rim.polar
