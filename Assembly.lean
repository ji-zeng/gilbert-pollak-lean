import Reduction
import Reciprocal
import Work
import PhysicalLines
import Triangles

/-!
The common endpoint of the analytic and combinatorial arguments.
The construction of a physical disk and its subdivision is an explicit
hypothesis here. Nothing in this file postulates that construction.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- The two directions are allowed to use separate choices of interior
points, paths, and line coordinates. Both use the same dual graph. -/
def HasPhysicalData (P : Finset ℂ) {A : Finset ℂ} (R : Reciprocal a b A l) : Prop :=
  ∃ (V M I D : Type) (_ : MetricSpace D)
    (J : Dissection P R.u R.p R.n R.X R.Y V M I)
    (F : PhysicalLines D R.E R.X) (H : PhysicalLines D R.E R.Y),
    Nonempty (PhysicalPaths F J.G.adjacent J.G.exterior J.x) ∧
    Nonempty (PhysicalPaths H J.G.adjacent J.G.exterior J.y)

/-- The physical geometry task for indecomposable minimizers with four
or more terminals. The reciprocal triangle layout is already supplied. -/
def DiskConstruction : Prop :=
  ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T → a ∈ T → 3 < T.card →
    ∀ R : Reciprocal a b (T.erase a) (steiner T), HasPhysicalData T R

theorem of_physical_data {A : Finset ℂ} (R : Reciprocal a b A l)
    (data : HasPhysicalData P R) : rho * mst P ≤ l := by
  obtain ⟨V,M,I,D,inst,J,F,H,⟨paths⟩,⟨paths'⟩⟩ := data
  exact (J.bound R.hu R.disk R.distinct paths.sweep paths'.sweep).trans_eq R.work

theorem gilbert_pollak_of_disk (build : DiskConstruction) : Conjecture := by
  refine full_reduction ?_
  intro T x y prime hx _ t
  by_cases small : T.card ≤ 3
  · exact steiner_ratio_card_le_three T small
  obtain ⟨R⟩ := t.reciprocal
  exact of_physical_data R (build T x y prime hx (by omega) R)

/-- An unconditional consequence. Any counterexample would require
an indecomposable Euclidean minimizing tree for which the physical
construction fails. The cardinality and tree claims are part of the proof. -/
theorem obstruction (bad : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ), Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧
      Full a b (T.erase a) (steiner T) ∧
      steiner T < rho * mst T ∧
      (∀ R : Reciprocal a b (T.erase a) (steiner T), ¬ HasPhysicalData T R) := by
  by_contra hn
  apply bad
  refine full_reduction ?_
  intro T x y prime hx _ t
  by_cases small : T.card ≤ 3
  · exact steiner_ratio_card_le_three T small
  by_contra! h
  exact hn ⟨T,x,y,prime,hx,by omega,t,h,fun R d => (not_le.mpr h) (of_physical_data R d)⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.of_physical_data
#print axioms GilbertPollak.Plane.gilbert_pollak_of_disk
#print axioms GilbertPollak.Plane.obstruction
