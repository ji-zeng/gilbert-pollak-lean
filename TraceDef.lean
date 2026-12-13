import Construction

/-! The ordered walks of an embedded branch, including their precise
splice at a fork. The row at the split visits the common vertex once. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows
open scoped Classical

inductive Traces (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) :
    ℕ → ℕ → Edges → ℂ → ℂ → Finset ℂ → ℝ → Set ℂ → (ℕ → List ℂ) → Prop
  | tip {i : ℕ} {a b : ℂ} {f : ℕ → List ℂ} (hab : a ≠ b) (leaf : p (i+1) = b)
      (base : vec u (X i) (Y i) - vec u (X (i+1)) (Y (i+1)) = ray a b)
      (fi : f i = [b,a]) (fj : f (i+1) = [a,b]) :
      Traces u p X Y i (i+1) (fun s t => s = i ∧ t = i+1) a b {b}
        (dist a b) (segment ℝ a b) f
  | fork {i k j : ℕ} {E F : Edges} {a b c d : ℂ} {P Q : Finset ℂ} {l r : ℝ}
      {S U : Set ℂ} {f g h : ℕ → List ℂ}
      (hab : a ≠ b) (base : vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b)
      (left : Traces u p X Y i k E b c P l S g)
      (right : Traces u p X Y k j F b d Q r U h)
      (apart : Disjoint P Q) (balance : ray b a + ray b c + ray b d = 0)
      (positive : det X Y i j < det X Y i k + det X Y k j)
      (siblings : ∀ x ∈ S, x ∈ U → x = b)
      (stem : ∀ x ∈ segment ℝ a b, x ∈ S ∪ U → x = b)
      (gi : ∃ li, g i = li ++ [b]) (hj : ∃ rj, h j = b :: rj)
      (hk : ∃ lk, h k = lk ++ [b]) (gk : ∃ rk, g k = b :: rk)
      (fi : f i = g i ++ [a]) (fj : f j = a :: h j) (fk : f k = h k ++ (g k).tail)
      (fl : ∀ m, i < m → m < k → f m = g m)
      (fr : ∀ m, k < m → m < j → f m = h m) :
      Traces u p X Y i j (fun s t => E s t ∨ F s t ∨ (s = i ∧ t = j))
        a b (P ∪ Q) (dist a b + l + r) (segment ℝ a b ∪ (S ∪ U)) f

theorem Traces.embedded {u a b : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    {i j : ℕ} {E : Edges} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {f : ℕ → List ℂ}
    (T : Traces u p X Y i j E a b P l S f) : Embedded u p X Y i j E a b P l S := by
  induction T with
  | tip hab leaf base => exact .tip hab leaf base
  | fork hab base _ _ dis bal pos sib stem _ _ _ _ _ _ _ _ _ ih ir =>
    exact .fork hab base ih ir dis bal pos sib stem

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Traces.embedded
