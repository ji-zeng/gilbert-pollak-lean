import GP
import Embedding

/-!
This reduction uses a topological condition on embedded trees only.
The construction in Inequality.lean supplies it through the implication
from AssemblyLemma. The condition makes no assumption about costs.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- Sufficient construction on embedded full trees. The root is a
distinct terminal. The lower orders do not need this construction. -/
def EmbeddedDiskLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l),
    a ∉ P → 3 < (insert a P).card → R.EmbeddedTree → HasCap R

theorem layouts_of_embedded (build : EmbeddedDiskLemma) : CompleteLayouts := by
  intro T a b _ ha hn R
  apply build a b _ _ R (notMem_erase _ _)
  · rwa [insert_erase ha]
  · exact R.embedded_minimum (by rw [insert_erase ha])

/-- Conditional only on the construction of the physical disk for embedded layouts. -/
theorem gilbert_pollak_of_embedded (build : EmbeddedDiskLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_layouts (layouts_of_embedded build)

/-- The counterexample reduction makes no assumption on physical disks. -/
theorem embedded_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
        R.EmbeddedTree ∧ ¬ HasCap R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,hn⟩ := counterexample_requires_uncappable_layout h
  exact ⟨T,a,b,R,prime,ha,hm,fail,R.embedded_minimum (by rw [insert_erase ha]),hn⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.layouts_of_embedded
#print axioms GilbertPollak.Plane.gilbert_pollak_of_embedded
#print axioms GilbertPollak.Plane.embedded_obstruction
