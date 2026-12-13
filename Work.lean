import Frame
import Incidence
import TreeLift

/-!
Cost of replacing the full tree by chords. A displacement in the two
scalar coordinates is measured in the rotated triangular lattice frame.
Once every jump points along its chord, the sum is a boundary integral.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
open Rows

variable {V A I : Type*} {n : ℕ} {G : Network V A I n} {P : Finset ℂ}

theorem dot_force {z w : ℂ} (h : ∃ k : ℝ, 0 ≤ k ∧ w = (k : ℂ) * z) :
    ‖z‖ * ‖w‖ = dot z w := by
  obtain ⟨k,hk,rfl⟩ := h
  rw [norm_mul, Complex.norm_of_nonneg hk, dot]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  linear_combination k * hs

theorem sum_dot (inc : G.Incidence) (p : A → ℂ) (w : V → ℂ) (z : ℕ → ℂ)
    (hz : ∀ f j, G.exterior f j → w f = z j) :
    ∑ e ∈ G.edges, dot (p (G.source e) - p (G.target e)) (w (G.left e) - w (G.right e))
      = flux (p ∘ G.original) z n := by
  simp only [dot,flux,Complex.sub_re,Complex.sub_im,sum_add_distrib,Function.comp_apply]
  exact congrArg₂ (· + ·)
    (inc.sum_eq (fun a => (p a).re) (fun f => (w f).re) (fun j => (z j).re)
      (fun f j h => congrArg Complex.re (hz f j h)))
    (inc.sum_eq (fun a => (p a).im) (fun f => (w f).im) (fun j => (z j).im)
      (fun f j h => congrArg Complex.im (hz f j h)))

/-- The remaining inputs refer to positions, orientation, incidence,
the two slope coordinates, and their direction along each edge.
The lifting and the spanning tree estimates are conclusions. -/
structure Dissection (P : Finset ℂ) (u : ℂ) (p : ℕ → ℂ) (n : ℕ)
    (X Y : ℕ → ℤ) (V A I : Type*) where
  G : Network V A I n
  realize : Realization G P
  sites : ∀ i ≤ n, realize.p (G.original i) = p i
  tree : G.RootedDual
  inc : G.Incidence
  x : V → ℝ
  y : V → ℝ
  outer : ∀ f j, G.exterior f j → x f = (X j : ℝ) ∧ y f = (Y j : ℝ)
  jump : ∀ e ∈ G.edges, ∃ k : ℝ, 0 ≤ k ∧
    vec u (x (G.left e)) (y (G.left e)) - vec u (x (G.right e)) (y (G.right e))
      = (k : ℂ) * (realize.p (G.source e) - realize.p (G.target e))

namespace Dissection
variable {u : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    (D : Dissection P u p n X Y V A I)

theorem work (hu : ‖u‖ = 1) :
    ∑ e ∈ D.G.edges, D.G.length e * Real.sqrt
      ((D.x (D.G.left e) - D.x (D.G.right e))^2 + (D.y (D.G.left e) - D.y (D.G.right e))^2 -
      (D.x (D.G.left e) - D.x (D.G.right e)) * (D.y (D.G.left e) - D.y (D.G.right e))) =
      flux p (fun i => vec u (X i) (Y i)) n := by
  let w (f : V) := vec u (D.x f) (D.y f)
  let z (i : ℕ) := vec u (X i) (Y i)
  have he (f i) (hi : D.G.exterior f i) : w f = z i := by
    unfold w z
    rw [(D.outer f i hi).1,(D.outer f i hi).2]
  have hw := sum_dot D.inc D.realize.p w z he
  refine Eq.trans ?_ (hw.trans ?_)
  · refine sum_congr rfl ?_
    intro e h
    rw [← vec_sq hu, Real.sqrt_sq (norm_nonneg _), ← vec_sub, D.realize.length _ h,dist_eq_norm]
    exact dot_force (D.jump e h)
  · unfold flux
    refine sum_congr rfl ?_
    intro i hi
    have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have le' : Network.nextMark n i ≤ n := by unfold Network.nextMark; split <;> omega
    rw [Function.comp_apply, Function.comp_apply, D.sites _ le, D.sites _ le']

theorem bound (hu : ‖u‖ = 1) {E : Edges} (T : Disk (det X Y) 0 n E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X D.G.adjacent D.G.exterior D.x)
    (sy : Sweep E Y D.G.adjacent D.G.exterior D.y) :
    rho * mst P ≤ flux p (fun i => vec u (X i) (Y i)) n := by
  obtain ⟨Z, B, hx, hy, hv⟩ := tree_lift D.G D.x D.y D.tree
  rw [← hx] at sx
  rw [← hy] at sy
  apply (network_certificate T hne sx sy D.inc.stokes B D.realize.lower).trans_eq
  refine Eq.trans ?_ (D.work hu)
  unfold Sorted.forceCost
  refine sum_congr rfl ?_
  intro e he
  rw [hv e he]

end Dissection
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Dissection.work
#print axioms GilbertPollak.Plane.Dissection.bound
