import GapJoin
import JunctionFan
import MeshBoundaryCharts
import MeshRegular

/-!
The planar Gilbert–Pollak inequality.

The earlier sufficient condition PastingLemma is discharged by the
actual contour construction. The final statement has no geometric
hypotheses and quantifies over all finite subsets of the plane.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable {f : ℕ → List ℂ}

def Plans.buildGeometry (G : Plans R S) (T : RootTrace R S f)
    (hf : G.Follows f) (ha : a ∉ P) : G.Geometry := by
  let reg := G.regular T hf
  let hs := G.simple_of_trace T hf
  let hp := G.pairs_of_trace T hf
  let H := G.rim ha reg
  exact {
    inside := G.inside
    charts := G.charts hs hp (fun _ _ h => G.junction_fan T hf reg h)
    meet := G.gap_meet T hf reg
    contact := G.contact T hf reg
    M := H.M
    boundary := H.boundary
    terminal := H.terminal
    original := H.original
    sites := H.sites
    start := H.start
    stop := H.stop
    side := H.side
    out := H.out
    collar := H.collar
    unmarked := H.unmarked
    outer := H.outer
    label := H.label
    unique := H.unique
    walk := H.walk
    polar := H.polar ha reg hs hp
    stack := G.stack reg hs hp
    shared := G.shared T hf reg
    fork := G.triple_point T hf reg
  }

/-- Each embedded layout admits a suitable pasting. -/
theorem pasting : PastingLemma := by
  intro a b P l R S ha hm embedded _
  obtain ⟨f,G,T,hf⟩ := R.traced_plans embedded hm
  exact ⟨G,⟨G.buildGeometry T hf ha⟩⟩

theorem assembly : AssemblyLemma := pasting.assembly

/-- For every finite terminal set in the Euclidean plane, allowing
Steiner vertices saves at most a fraction 1 − √3/2 of the MST length. -/
theorem gilbert_pollak (T : Finset ℂ) :
    Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_pasting pasting T

theorem conjecture : Conjecture := gilbert_pollak

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Plans.buildGeometry
#print axioms GilbertPollak.Plane.pasting
#print axioms GilbertPollak.Plane.assembly
#print axioms GilbertPollak.Plane.gilbert_pollak
#print axioms GilbertPollak.Plane.conjecture
