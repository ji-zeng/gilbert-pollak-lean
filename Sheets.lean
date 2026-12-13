import LocalModel

/-!
A finite family of convex planar pieces with point identifications.
D is just a type. We construct its topology, allowing different elements
of D to have the same developed coordinate. All tests on closed sets in
the input are in the ordinary complex plane.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric
open scoped Topology
variable {D : Type}

/-- A finite collection of pieces. On each one the development is
injective, and common points of any pair form a closed planar set. -/
structure Sheets (D : Type) where
  p : D → ℂ
  tiles : Set (Set D)
  fin : tiles.Finite
  cover : ∀ x, ∃ T ∈ tiles, x ∈ T
  compact : ∀ T ∈ tiles, IsCompact (p '' T)
  injective : ∀ T ∈ tiles, InjOn p T
  convex : ∀ T ∈ tiles, Convex ℝ (p '' T)
  closed : ∀ T ∈ tiles, ∀ U ∈ tiles, IsClosed (p '' (T ∩ U))

namespace Sheets
variable (B : Sheets D)

def Near (x y : D) : Prop := ∃ T ∈ B.tiles, x ∈ T ∧ y ∈ T

theorem self (x : D) : B.Near x x := by
  obtain ⟨T,ht,hx⟩ := B.cover x
  exact ⟨T,ht,hx,hx⟩

def Supported (x : D) (s : Set D) : Prop :=
  ∃ r > 0, ∀ y, B.Near x y → dist (B.p y) (B.p x) < r → y ∈ s

def Induced (t : TopologicalSpace D) : Prop :=
  letI := t
  T2Space D ∧ Continuous B.p ∧ (∀ T ∈ B.tiles, IsCompact T) ∧
    ∀ x : D, ∀ s : Set D, s ∈ 𝓝 x ↔ B.Supported x s

theorem near_eq {x y : D} (h : B.Near x y) (eq : B.p x = B.p y) : x = y := by
  obtain ⟨T,ht,hx,hy⟩ := h
  exact B.injective T ht hx hy eq

end Sheets
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Sheets.near_eq
