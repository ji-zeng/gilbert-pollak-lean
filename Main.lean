import Surface
import Construction

/-!
A reduction to realizing the finite triangle recipes as a polygonal
surface. The final proof in Inequality.lean constructs the geometry
directly from plans that follow the tree contour.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- A sufficient gluing condition. Glue each cap along its tree bank.
Only the banks are identified, even when other developed points agree.
The construction of Recipes for every such layout is a separate theorem. -/
def GluingLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Recipes R S → HasSurface R

theorem surface_of_gluing (glue : GluingLemma) : SurfaceLemma := by
  rintro a b P l R ha hm ⟨S,T⟩
  exact glue a b P l R S ha hm T (R.recipes T hm)

/-- Conditional Euclidean Gilbert–Pollak inequality, for every cardinality. -/
theorem gilbert_pollak_of_gluing (glue : GluingLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_surfaces (surface_of_gluing glue)

/-- The unconditional reduction includes a finite triangle recipe for
each bank, even in a hypothetical counterexample. -/
theorem gluing_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Recipes R S ∧ ¬ HasSurface R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,⟨S,tree⟩,absent⟩ := embedded_obstruction h
  have recipes := R.recipes tree (by rwa [insert_erase ha])
  exact ⟨T,a,b,R,S,prime,ha,hm,fail,tree,recipes,fun hs => absent hs.hasCap⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.gilbert_pollak_of_gluing
#print axioms GilbertPollak.Plane.gluing_obstruction
