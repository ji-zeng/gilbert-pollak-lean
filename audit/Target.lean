import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation

/-!
A standalone statement in Cartesian coordinates. Only Mathlib is imported.
Every edge can be followed in either direction. A tree on P has endpoints
in P, connects P, and loses connectivity across any edge that is deleted.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollakAudit
open Finset Relation
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Network := Finset (Point × Point)

def length (F : Network) : ℝ :=
  ∑ e ∈ F, Real.sqrt ((e.1.1 - e.2.1)^2 + (e.1.2 - e.2.2)^2)

def reachable (F : Network) (x y : Point) : Prop :=
  ReflTransGen (fun u v => (u,v) ∈ F ∨ (v,u) ∈ F) x y

def connects (P : Finset Point) (F : Network) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, reachable F x y

def tree (P : Finset Point) (T : Network) : Prop :=
  T ⊆ P ×ˢ P ∧ connects P T ∧ ∀ e ∈ T, ¬ reachable (T.erase e) e.1 e.2

def Statement : Prop :=
  ∀ P : Finset Point, ∃ T : Network, tree P T ∧
    (∀ U : Network, tree P U → length T ≤ length U) ∧
    ∀ F : Network, connects P F → Real.sqrt 3 / 2 * length T ≤ length F

end GilbertPollakAudit
#print axioms GilbertPollakAudit.Statement
