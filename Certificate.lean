import Connectivity

/-!
Cost theorem for the abstract data produced by the geometric proof.
Existence of these data for an arbitrary Steiner tree is not formalized.
-/
set_option autoImplicit false

open Finset
namespace GilbertPollak
open Rows

variable {V A I : Type*} {n : ℕ}

/-- A finite collection of oriented primal edges with dual nodes on the two
sides. All copies of terminals are separate elements of A. Original marks
are given by original 0, ..., original n in contour order. -/
structure Network (V A I : Type*) (n : ℕ) where
  edges : Finset I
  source : I → A
  target : I → A
  left : I → V
  right : I → V
  original : ℕ → A
  exterior : V → ℕ → Prop
  length : I → ℝ
  nonnegative : ∀ e ∈ edges, 0 ≤ length e

namespace Network
variable (G : Network V A I n)

def adjacent (f g : V) : Prop :=
  ∃ e ∈ G.edges, G.left e = f ∧ G.right e = g

def nextMark (n i : ℕ) : ℕ := if i < n then i+1 else 0

/-- Incidence identity. On a polygon dissection this is just telescoping:
all inner face sums vanish, and the exposed arc from k to its successor
retains its two endpoint terms. It is required for every coloring and
every potential with the indicated exterior values. -/
def Stokes : Prop :=
  ∀ k ≤ n, ∀ χ : A → ℤ, ∀ ψ : V → ℤ,
    (∀ f j, G.exterior f j → ψ f = if k = j then 1 else 0) →
    ∑ e ∈ G.edges, (χ (G.source e) - χ (G.target e)) *
      (ψ (G.left e) - ψ (G.right e)) =
      χ (G.original (nextMark n k)) - χ (G.original k)

/-- Cut characterization of a subgraph connecting all originals.
Integer-valued colors are constant on every component. -/
def Connects (h : I → ℝ) : Prop :=
  ∀ χ : A → ℤ, (∀ e ∈ G.edges, h e ≠ 0 → χ (G.source e) = χ (G.target e)) →
  ∀ k ≤ n, χ (G.original k) = χ (G.original 0)

/-- The only minimum-spanning-tree property needed below. -/
def CostLowerBound (M : ℝ) : Prop :=
  ∀ h : I → ℝ, (∀ e ∈ G.edges, h e = 0 ∨ h e = 1) → G.Connects h →
      M ≤ ∑ e ∈ G.edges, G.length e * h e

end Network

abbrev Lift (V : Type*) := V → Fin 3 → ℝ

noncomputable def coord (Z : Lift V) (i : Fin 3) (f : V) : ℝ := Z f i - Z f 2

noncomputable def rounded (Z : Lift V) (i : Fin 3) (u : ℝ) (f : V) : ℤ :=
  ⌊Z f i + u⌋ - ⌊Z f 2 + u⌋

theorem rounding_error (Z : Lift V) (i : Fin 3) (u : ℝ) (f : V) :
    |coord Z i f - (rounded Z i u f : ℝ)| < 1 := by
  unfold coord rounded
  rw [Int.cast_sub]
  exact axis_error u (Z f i) (Z f 2)

/-- As in a median-minimizing lift, each edge has a high, low and
unchanged coordinate. Their order may differ from one edge to another. -/
structure Sorted (G : Network V A I n) (Z : Lift V) where
  hi : I → Fin 3
  lo : I → Fin 3
  pos : ∀ e ∈ G.edges, 0 ≤ Z (G.left e) (hi e) - Z (G.right e) (hi e)
  neg : ∀ e ∈ G.edges, Z (G.left e) (lo e) - Z (G.right e) (lo e) ≤ 0
  rest : ∀ e ∈ G.edges, ∀ i, i = hi e ∨ i = lo e ∨ Z (G.left e) i = Z (G.right e) i

variable {G : Network V A I n} {Z : Lift V}

namespace Sorted
variable (B : Sorted G Z)

def highL (e : I) := Z (G.left e) (B.hi e)
def highR (e : I) := Z (G.right e) (B.hi e)
def lowL (e : I) := Z (G.left e) (B.lo e)
def lowR (e : I) := Z (G.right e) (B.lo e)

noncomputable def flag (u : ℝ) (e : I) :=
  activated u (B.highL e) (B.highR e) (B.lowL e) (B.lowR e)

noncomputable def forceCost : ℝ :=
  ∑ e ∈ G.edges, G.length e * Real.sqrt
    ((B.highL e - B.highR e)^2 + (B.lowL e - B.lowR e)^2 -
        (B.highL e - B.highR e) * (B.lowL e - B.lowR e))

theorem flag_binary (u : ℝ) (e : I) : B.flag u e = 0 ∨ B.flag u e = 1 := by
  unfold flag activated
  split <;> simp

theorem inactive {e : I} (he : e ∈ G.edges) {u : ℝ} (h : B.flag u e = 0) :
    ∀ i, rounded Z i u (G.left e) = rounded Z i u (G.right e) := by
  unfold flag activated at h
  split at h
  · next H =>
      have hall (i : Fin 3) : cut u (Z (G.left e) i) = cut u (Z (G.right e) i) := by
        rcases B.rest e he i with hh | hl | hh
        · rw [hh]; exact H.1
        · rw [hl]; exact H.2
        · rw [hh]
      have hfloor (i : Fin 3) : ⌊Z (G.left e) i + u⌋ = ⌊Z (G.right e) i + u⌋ := by
        exact Int.cast_injective (α := ℝ) (hall i)
      intro i
      unfold rounded
      rw [hfloor i, hfloor 2]
  · norm_num at h

end Sorted

/-- The non-geometric conclusion. The line schedules give distinguishing
dual functions. Telescoping against a component coloring then proves that
the active edges connect the originals before any copies are identified. -/
theorem connected_flags {E : Edges} {X Y : ℕ → ℤ}
    (T : Disk (det X Y) 0 n E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X G.adjacent G.exterior (coord Z 0))
    (sy : Sweep E Y G.adjacent G.exterior (coord Z 1))
    (hs : G.Stokes) (B : Sorted G Z) (u : ℝ) :
    G.Connects (B.flag u) := by
  intro χ hχ
  have step (k : ℕ) (hk : k < n) :
      χ (G.original (k+1)) = χ (G.original k) := by
    obtain ⟨ψ, hp, hc⟩ := distinguish T hne sx sy
      (rounded Z 0 u) (rounded Z 1 u) (rounding_error Z 0 u) (rounding_error Z 1 u) k
    have H := hs k (Nat.le_of_lt hk) χ ψ hp
    simp only [Network.nextMark, hk, ↓reduceIte] at H
    apply sub_eq_zero.mp
    rw [← H]
    apply sum_eq_zero
    intro e he
    by_cases h : B.flag u e = 0
    · have h' := B.inactive he h
      have ha : G.adjacent (G.left e) (G.right e) := ⟨e, he, rfl, rfl⟩
      rw [hc _ _ ha (h' 0) (h' 1), sub_self, mul_zero]
    · rw [hχ e he h, sub_self, zero_mul]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => exact (step k hk).trans (ih (by omega))

/-- Conditional cost theorem. The hypotheses are all displayed.
In particular the geometric construction of the disk, the envelope,
the support and stability of each trace, the incidence identity, the
choice of lifts and the equilibrium work identity must be supplied. -/
theorem network_certificate {E : Edges} {X Y : ℕ → ℤ}
    (T : Disk (det X Y) 0 n E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X G.adjacent G.exterior (coord Z 0))
    (sy : Sweep E Y G.adjacent G.exterior (coord Z 1))
    (hs : G.Stokes) (B : Sorted G Z) {M : ℝ} (hM : G.CostLowerBound M) :
    (Real.sqrt 3 / 2) * M ≤ B.forceCost := by
  apply metric_certificate G.edges G.length B.highL B.highR B.lowL B.lowR
    G.nonnegative B.pos B.neg M
  intro u _ _
  exact hM (B.flag u) (fun e _ => B.flag_binary u e)
    (connected_flags T hne sx sy hs B u)

end GilbertPollak
#print axioms GilbertPollak.connected_flags
#print axioms GilbertPollak.network_certificate
