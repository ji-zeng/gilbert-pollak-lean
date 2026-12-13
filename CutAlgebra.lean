import DartMatch
import Forest
import Plane

/-!
A one-chord criterion. To integrate in the dual and to telescope around
every resulting face, it suffices to separate the two sides of each
chord individually. A separating function takes value one on the left,
zero on the right, and traces the boundary from the head to the tail.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V A E W : Type*} [Fintype E] [Fintype W] {n : ℕ}

structure CutSystem (V A E W : Type*) (n : ℕ) [Fintype E] [Fintype W] where
  orig : ℕ → A
  src : E → A
  dst : E → A
  left : E → V
  right : E → V
  start : W → A
  stop : W → A
  face : W → V
  gap : W → ℕ
  bound : ∀ w, gap w ≤ n
  total : ∀ χ : A → ℤ, ∑ w : W, (χ (start w) - χ (stop w)) = 0
  side : ∀ k ≤ n, ∀ χ : A → ℤ,
    ∑ w : W, (χ (start w) - χ (stop w)) * (if k = gap w then 1 else 0) =
      χ (orig k) - χ (orig (Network.nextMark n k))
  connected : ∀ f : V → ℤ, (∀ e, f (left e) = f (right e)) → ∀ v w, f v = f w
  sep : E → V → ℤ
  one : ∀ e, sep e (left e) - sep e (right e) = 1
  other : ∀ e d, d ≠ e → sep e (left d) = sep e (right d)
  boundary : ∀ e, ∀ χ : A → ℤ, ∑ w : W, (χ (start w)-χ (stop w)) * sep e (face w) =
    χ (dst e) - χ (src e)

namespace CutSystem
variable (C : CutSystem V A E W n)

def network (pos : A → ℂ) : Network (V ⊕ W) A (E ⊕ W) n where
  edges := univ
  source := Sum.elim C.src C.start
  target := Sum.elim C.dst C.stop
  left := Sum.elim (Sum.inl ∘ C.left) (Sum.inl ∘ C.face)
  right := Sum.elim (Sum.inl ∘ C.right) Sum.inr
  original := C.orig
  exterior := fun f j => match f with
    | Sum.inl _ => False
    | Sum.inr w => C.gap w = j
  length := fun e => dist (pos (Sum.elim C.src C.start e)) (pos (Sum.elim C.dst C.stop e))
  nonnegative := fun _ _ => dist_nonneg

theorem separate (pos : A → ℂ) (e : E ⊕ W) (_ : e ∈ (C.network pos).edges) :
    ∃ f : V ⊕ W → ℤ, f ((C.network pos).left e) - f ((C.network pos).right e) = 1 ∧
      ∀ d ∈ (C.network pos).edges, d ≠ e → f ((C.network pos).left d) = f ((C.network pos).right d) := by
  cases e with
  | inl e =>
    refine ⟨Sum.elim (C.sep e) (C.sep e ∘ C.face), C.one e, ?_⟩
    rintro (d|w) _ h
    · exact C.other e d (fun hd => h (congrArg Sum.inl hd))
    · rfl
  | inr w =>
    refine ⟨Sum.elim (fun _ => 0) (fun u => if u = w then -1 else 0), ?_, ?_⟩
    · simp [network]
    rintro (d|u) _ h
    · rfl
    · have h' : u ≠ w := fun hu => h (congrArg Sum.inr hu)
      simp [network,h']

theorem tree (pos : A → ℂ) : (C.network pos).RootedDual :=
  (C.network pos).rooted_of_separable (C.separate pos)

theorem expand [Nonempty V] (f : V → ℤ) :
    ∃ t : ℤ, ∀ v, f v = t + ∑ e, C.sep e v * (f (C.left e) - f (C.right e)) := by
  let g (v : V) := ∑ e, C.sep e v * (f (C.left e) - f (C.right e))
  have hg (d : E) : g (C.left d) - g (C.right d) = f (C.left d) - f (C.right d) := by
    unfold g
    rw [← sum_sub_distrib, sum_eq_single_of_mem d (mem_univ d)]
    · rw [← sub_mul,C.one,one_mul]
    intro e _ he
    rw [C.other e d (Ne.symm he),sub_self]
  let a := Classical.arbitrary V
  have H := C.connected (fun v => f v - g v) (fun d => by linarith [hg d])
  exact ⟨_, fun v => (sub_eq_iff_eq_add.mp (H v a))⟩

theorem telescope [Nonempty V] (f : V → ℤ) (χ : A → ℤ) :
    ∑ w, (χ (C.start w)-χ (C.stop w)) * f (C.face w) =
    ∑ e, (χ (C.dst e)-χ (C.src e)) * (f (C.left e) - f (C.right e)) := by
  obtain ⟨t,ht⟩ := C.expand f
  simp_rw [ht (C.face _), mul_add, mul_sum]
  rw [sum_add_distrib, ← sum_mul, C.total, zero_mul, zero_add, sum_comm]
  refine sum_congr rfl ?_
  intro e _
  simp_rw [← mul_assoc]
  rw [← sum_mul, C.boundary e χ]

theorem stokes [Nonempty V] (pos : A → ℂ) : (C.network pos).Stokes := by
  intro k hk χ ψ hψ
  let f (v : V) := ψ (.inl v)
  have he (w : W) : ψ (.inr w) = if k = C.gap w then 1 else 0 := hψ _ _ rfl
  change ∑ e : E ⊕ W, _ = _
  rw [Fintype.sum_sum_type]
  simp only [network,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,he]
  have H := C.telescope f χ
  have K : ∑ e, (χ (C.src e)-χ (C.dst e)) * (f (C.left e) - f (C.right e)) =
      -∑ w, (χ (C.start w)-χ (C.stop w)) * f (C.face w) := by
    rw [H,← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro e _
    ring
  change ∑ e, (χ (C.src e)-χ (C.dst e)) * (f (C.left e) - f (C.right e)) +
    ∑ w, (χ (C.start w)-χ (C.stop w)) * (f (C.face w) - (if k = C.gap w then 1 else 0)) = _
  rw [K]
  simp_rw [mul_sub (χ (C.start _) - χ (C.stop _))]
  rw [sum_sub_distrib,C.side k hk χ]
  ring

theorem incidence [Nonempty V] (pos : A → ℂ) : (C.network pos).Incidence := by
  apply (C.network pos).incidence_of_stokes (C.stokes pos)
  · rintro (v|w) i j h h'
    · exact False.elim h
    · exact (show C.gap w = i from h).symm.trans h'
  · rintro (v|w) i h
    · exact False.elim h
    · exact (show C.gap w = i from h) ▸ C.bound w

end CutSystem
end GilbertPollak
#print axioms GilbertPollak.CutSystem.tree
#print axioms GilbertPollak.CutSystem.incidence
