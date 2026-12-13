module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Relation

/-!
# The Gilbert–Pollak inequality in the Euclidean plane

Fix a finite terminal set `P`. An edge is stored as a pair of points and can
be traversed either way. Reachability is by a finite walk, possibly empty.
Length sums the Euclidean distances of the stored pairs. Listing both
orientations charges twice, so it cannot improve a minimum.

A tree uses only terminals, connects them and loses the path between the
ends of any deleted edge. This last condition excludes cycles, loops and
oppositely oriented copies. In contrast, the competing network `F` may
use arbitrary extra points, with no bound on their number. There is no
nondegeneracy or planarity condition on the drawing.

The empty edge set serves for zero or one terminal. For two or more
terminals, taking the infimum over `F` gives the usual Steiner ratio bound.
The theorem concerns only the inequality.
-/

open Finset Relation
open scoped Classical

/-- Some minimum spanning tree on the terminals has length at most
`2 / √3` times the length of every finite network connecting them. -/
public theorem GilbertPollakAudit.gilbert_pollak :
    let Point := ℝ × ℝ
    let Network := Finset (Point × Point)
    let length := fun F : Network =>
      ∑ e ∈ F, Real.sqrt ((e.1.1 - e.2.1)^2 + (e.1.2 - e.2.2)^2)
    let reachable := fun (F : Network) (x y : Point) =>
      ReflTransGen (fun u v => (u,v) ∈ F ∨ (v,u) ∈ F) x y
    let connects := fun (P : Finset Point) (F : Network) =>
      ∀ x ∈ P, ∀ y ∈ P, reachable F x y
    let tree := fun (P : Finset Point) (T : Network) =>
      T ⊆ P ×ˢ P ∧ connects P T ∧ ∀ e ∈ T, ¬ reachable (T.erase e) e.1 e.2
    ∀ P : Finset Point, ∃ T : Network, tree P T ∧
      (∀ U : Network, tree P U → length T ≤ length U) ∧
      ∀ F : Network, connects P F → Real.sqrt 3 / 2 * length T ≤ length F := by
  sorry
