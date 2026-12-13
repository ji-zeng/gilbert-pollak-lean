import Turn
import Mathlib.Algebra.BigOperators.Intervals

/-!
The reciprocal disk and the boundary work of an ordered full tree.

On the interval [i,j] the leaves occur in slots i+1 through j. The
oriented force from the anchor a to the next vertex b is the difference
of the two gap labels at i and j. A fork inserts a third gap, in the
order that makes the triangle positively oriented. The integer labels
can coincide at nonadjacent gaps.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows
open scoped Classical

/-- The rooted tree, its contour order and its reciprocal triangulation
are specified together. The anchor need not be the mark in slot i for
a subtree, since slot i can hold the preceding subtree's last leaf. -/
inductive Layout (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) :
    ℕ → ℕ → Edges → ℂ → ℂ → Finset ℂ → ℝ → Prop
  | tip {i : ℕ} {a b : ℂ} (h : a ≠ b) (leaf : p (i+1) = b)
      (base : vec u (X i) (Y i) - vec u (X (i+1)) (Y (i+1)) = ray a b) :
      Layout u p X Y i (i+1) (fun s t => s = i ∧ t = i+1) a b {b} (dist a b)
  | fork {i k j : ℕ} {E F : Edges} {a b c d : ℂ} {P Q : Finset ℂ} {l r : ℝ}
      (h : a ≠ b) (base : vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b)
      (left : Layout u p X Y i k E b c P l)
      (right : Layout u p X Y k j F b d Q r)
      (apart : Disjoint P Q) (balance : ray b a + ray b c + ray b d = 0)
      (positive : det X Y i j < det X Y i k + det X Y k j) :
      Layout u p X Y i j (fun s t => E s t ∨ F s t ∨ (s = i ∧ t = j))
        a b (P ∪ Q) (dist a b + l + r)

variable {u a b c d : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P Q : Finset ℂ} {l r : ℝ}

namespace Layout

theorem full (T : Layout u p X Y i j E a b P l) : Full a b P l := by
  induction T with
  | tip h => exact .tip h
  | fork h _ _ _ apart balance _ hl hr => exact .fork h hl hr apart balance

theorem disk (T : Layout u p X Y i j E a b P l) : Disk (det X Y) i j E := by
  induction T with
  | tip => exact .side _
  | fork _ _ _ _ _ _ positive hl hr => exact .split hl hr positive

theorem base (T : Layout u p X Y i j E a b P l) :
    vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b := by
  cases T with
  | tip _ _ he => exact he
  | fork _ he => exact he

private theorem base_ne
    (h : a ≠ b) (he : vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b) :
    X i ≠ X j ∨ Y i ≠ Y j := by
  by_contra! hh
  rw [hh.1, hh.2, sub_self] at he
  have hr := ray_norm h
  rw [← he, norm_zero] at hr
  exact zero_ne_one hr

theorem distinct (T : Layout u p X Y i j E a b P l) :
    ∀ s t, E s t → X s ≠ X t ∨ Y s ≠ Y t := by
  induction T with
  | tip h _ he =>
    rintro s t ⟨rfl, rfl⟩
    exact base_ne h he
  | fork h he _ _ _ _ _ hl hr =>
    intro s t e
    rcases e with e | e | ⟨rfl, rfl⟩
    · exact hl s t e
    · exact hr s t e
    · exact base_ne h he

theorem leaves (T : Layout u p X Y i j E a b P l) (x : ℂ) :
    x ∈ P ↔ ∃ k, i < k ∧ k ≤ j ∧ p k = x := by
  induction T with
  | @tip i a b h leaf he =>
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact ⟨i+1, by omega, le_rfl, leaf⟩
    · rintro ⟨k, hk, hk', rfl⟩
      rw [show k = i+1 by omega, leaf]
  | @fork i k j E F a b c d P Q l r _ _ L R _ _ _ hl hr =>
    rw [mem_union, hl, hr]
    have hik := L.disk.lt
    have hkj := R.disk.lt
    constructor
    · rintro (⟨s, h₁, h₂, hs⟩ | ⟨s, h₁, h₂, hs⟩)
      · exact ⟨s, h₁, by omega, hs⟩
      · exact ⟨s, by omega, h₂, hs⟩
    · rintro ⟨s, h₁, h₂, hs⟩
      rcases le_or_gt s k with h | h
      · exact Or.inl ⟨s, h₁, h, hs⟩
      · exact Or.inr ⟨s, h, h₂, hs⟩

/-- Only the leaf slots (i,j] and the gap slots [i,j] matter. -/
theorem relabel (T : Layout u p X Y i j E a b P l)
    {q : ℕ → ℂ} {S W : ℕ → ℤ}
    (hp : ∀ s, i < s → s ≤ j → q s = p s)
    (hx : ∀ s, i ≤ s → s ≤ j → S s = X s)
    (hy : ∀ s, i ≤ s → s ≤ j → W s = Y s) : Layout u q S W i j E a b P l := by
  induction T with
  | @tip i a b h leaf he =>
    refine .tip h ((hp _ (by omega) le_rfl).trans leaf) ?_
    rw [hx i le_rfl (by omega), hy i le_rfl (by omega),
        hx (i+1) (by omega) le_rfl, hy (i+1) (by omega) le_rfl]
    exact he
  | @fork i k j E F a b c d P Q l r h he L R hd hb pos hl hr =>
    have hik := L.disk.lt
    have hkj := R.disk.lt
    have hl' := hl (fun s hs hs' => hp s hs (by omega))
      (fun s hs hs' => hx s hs (by omega)) (fun s hs hs' => hy s hs (by omega))
    have hr' := hr (fun s hs hs' => hp s (by omega) hs')
      (fun s hs hs' => hx s (by omega) hs') (fun s hs hs' => hy s (by omega) hs')
    refine .fork h ?_ hl' hr' hd hb ?_
    · rw [hx i le_rfl (by omega), hy i le_rfl (by omega),
          hx j (by omega) le_rfl, hy j (by omega) le_rfl]
      exact he
    · unfold det
      rw [hx i le_rfl (by omega), hy i le_rfl (by omega),
          hx j (by omega) le_rfl, hy j (by omega) le_rfl,
          hx k (by omega) (by omega), hy k (by omega) (by omega)]
      exact pos

private theorem ray_work (h : a ≠ b) :
    dot b (ray a b) = dist a b + dot a (ray a b) := by
  have hn : (↑(dist a b) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  have he : (↑(dist a b) : ℂ) * ray a b = b - a := mul_div_cancel₀ _ hn
  have hs : (ray a b).re * (ray a b).re + (ray a b).im * (ray a b).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, ray_norm h]
    norm_num
  calc
    _ = dot (b-a) (ray a b) + dot a (ray a b) := by
      simp only [dot, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by
      rw [← he]
      simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination dist a b * hs

/-- Work of all the leaves of a subtree, excluding the anchor. -/
theorem leaf_work (T : Layout u p X Y i j E a b P l) :
    ∑ k ∈ Ico i j, dot (p (k+1))
      (vec u (X k) (Y k) - vec u (X (k+1)) (Y (k+1))) =
    l + dot a (vec u (X i) (Y i) - vec u (X j) (Y j)) := by
  induction T with
  | @tip i a b h leaf he =>
    rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add, leaf, he]
    exact ray_work h
  | @fork i k j E F a b c d P Q l r h he L R hd hb pos hl hr =>
    rw [← sum_Ico_consecutive _ L.disk.lt.le R.disk.lt.le, hl, hr]
    have add : dot b (vec u (X i) (Y i) - vec u (X k) (Y k)) +
               dot b (vec u (X k) (Y k) - vec u (X j) (Y j)) =
               dot b (vec u (X i) (Y i) - vec u (X j) (Y j)) := by
      simp only [dot, Complex.sub_re, Complex.sub_im]
      ring
    rw [he, ray_work h] at add
    rw [he]
    linarith only [add]

end Layout

/-- The complete root interval, with the original anchor in slot zero. -/
structure Reciprocal (a b : ℂ) (P : Finset ℂ) (l : ℝ) where
  n : ℕ
  E : Edges
  p : ℕ → ℂ
  X : ℕ → ℤ
  Y : ℕ → ℤ
  u : ℂ
  hu : ‖u‖ = 1
  root : p 0 = a
  layout : Layout u p X Y 0 n E a b P l

namespace Reciprocal
variable (R : Reciprocal a b P l)

theorem disk : Disk (det R.X R.Y) 0 R.n R.E := R.layout.disk

theorem distinct : ∀ i j, R.E i j → R.X i ≠ R.X j ∨ R.Y i ≠ R.Y j :=
  R.layout.distinct

theorem covers : (range (R.n+1)).image R.p = insert a P := by
  ext x
  rw [mem_image, mem_insert, R.layout.leaves x]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have := mem_range.mp hk
    by_cases h : k = 0
    · exact Or.inl (h ▸ R.root)
    · exact Or.inr ⟨k, by omega, by omega, rfl⟩
  · rintro (rfl | ⟨k, _, hk, rfl⟩)
    · exact ⟨0, mem_range.mpr (by omega), R.root⟩
    · exact ⟨k, mem_range.mpr (by omega), rfl⟩

private theorem by_parts (p z : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range n, dot (p (i+1)) (z i - z (i+1)) =
    flux p z n + dot (p 0) (z 0 - z n) := by
  have h (i : ℕ) (hi : i ∈ range n) : Network.nextMark n i = i+1 :=
    ite_eq_left (mem_range.mp hi)
  calc
    _ = ∑ i ∈ range n, (dot (p (Network.nextMark n i) - p i) (z i) +
        (dot (p i) (z i) - dot (p (i+1)) (z (i+1)))) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [h i hi]
      simp only [dot, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub' (fun i => dot (p i) (z i)), flux, sum_range_succ,
          show Network.nextMark n n = 0 by simp [Network.nextMark]]
      have tail : dot (p 0) (z 0) - dot (p n) (z n) =
          dot (p 0 - p n) (z n) + dot (p 0) (z 0 - z n) := by
        simp only [dot, Complex.sub_re, Complex.sub_im]
        ring
      rw [tail, add_assoc]

theorem work : flux R.p (fun i => vec R.u (R.X i) (R.Y i)) R.n = l := by
  have h := R.layout.leaf_work
  rw [Nat.Ico_zero_eq_range, by_parts R.p (fun i => vec R.u (R.X i) (R.Y i)), R.root] at h
  exact add_right_cancel h

end Reciprocal

/- The endpoint labels are fixed in advance. The end index is produced by
the recursion, so the second subtree starts at the end of the first. -/
private def Located (u a b : ℂ) (P : Finset ℂ) (l : ℝ)
    (i : ℕ) (xi yi xj yj : ℤ) : Prop :=
  ∃ (j : ℕ) (E : Edges) (p : ℕ → ℂ) (X Y : ℕ → ℤ),
    X i = xi ∧ Y i = yi ∧ X j = xj ∧ Y j = yj ∧ Layout u p X Y i j E a b P l

private def merge {α : Type} (k : ℕ) (f g : ℕ → α) (s : ℕ) :=
  if s ≤ k then f s else g s

private theorem merge_right {α : Type} {k : ℕ} {f g : ℕ → α}
    (he : f k = g k) (s : ℕ) (hs : k ≤ s) : merge k f g s = g s := by
  rcases hs.eq_or_lt with rfl | h
  · simp [merge, he]
  · simp [merge, not_le.mpr h]

private theorem glue {xi yi xk yk xj yj : ℤ}
    (h : a ≠ b) (hd : Disjoint P Q) (hb : ray b a + ray b c + ray b d = 0)
    (base : vec u xi yi - vec u xj yj = ray a b)
    (pos : xi*yj - yi*xj < xi*yk - yi*xk + (xk*yj - yk*xj))
    (left : Located u b c P l i xi yi xk yk)
    (right : ∀ k, Located u b d Q r k xk yk xj yj) :
    Located u a b (P ∪ Q) (dist a b + l + r) i xi yi xj yj := by
  obtain ⟨k, E, p, X, Y, hiX, hiY, hkX, hkY, L⟩ := left
  obtain ⟨j, F, q, S, W, hkS, hkW, hjS, hjW, R⟩ := right k
  have hik := L.disk.lt
  have hkj := R.disk.lt
  have hx := merge_right (hkX.trans hkS.symm)
  have hy := merge_right (hkY.trans hkW.symm)
  have L' := L.relabel (q := merge k p q) (S := merge k X S) (W := merge k Y W)
    (fun s _ hs => by simp [merge, hs]) (fun s _ hs => by simp [merge, hs])
    (fun s _ hs => by simp [merge, hs])
  have R' := R.relabel (q := merge k p q) (S := merge k X S) (W := merge k Y W)
    (fun s hs _ => by simp [merge, not_le.mpr hs])
    (fun s hs _ => hx s hs) (fun s hs _ => hy s hs)
  have iX : merge k X S i = xi := by simp [merge, hik.le, hiX]
  have iY : merge k Y W i = yi := by simp [merge, hik.le, hiY]
  have jX := (hx j hkj.le).trans hjS
  have jY := (hy j hkj.le).trans hjW
  refine ⟨j, _, _, _, _, iX, iY, jX, jY, .fork h ?_ L' R' hd hb ?_⟩
  · rw [iX, iY, jX, jY]
    exact base
  · unfold det
    rw [iX, iY, jX, jY, hx k le_rfl, hy k le_rfl, hkS, hkW]
    exact pos

private theorem locate (hu : ‖u‖ = 1) (t : Full a b P l) :
    ∀ (i : ℕ) (xi yi xj yj : ℤ), vec u xi yi - vec u xj yj = ray a b →
      Located u a b P l i xi yi xj yj := by
  induction t with
  | @tip a b h =>
    intro i xi yi xj yj base
    let X (s : ℕ) := if s = i then xi else xj
    let Y (s : ℕ) := if s = i then yi else yj
    refine ⟨i+1, _, fun _ => b, X, Y, by simp [X], by simp [Y],
      by simp [X], by simp [Y], .tip h rfl ?_⟩
    simpa [X, Y] using base
  | @fork P Q l r a b c d h L R hd hb hl hr =>
    intro i xi yi xj yj base
    obtain ⟨xk, yk, pos, branches⟩ := reciprocal_split hu h L.ne R.ne hb base
    rcases branches with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · exact glue h hd hb base pos (hl i xi yi xk yk hL) (fun k => hr k xk yk xj yj hR)
    · have hb' : ray b a + ray b d + ray b c = 0 := by rw [add_right_comm]; exact hb
      rw [union_comm P Q, add_right_comm (dist a b) l r]
      exact glue h hd.symm hb' base pos (hr i xi yi xk yk hR) (fun k => hl k xk yk xj yj hL)

/-- Every positive full tree has a consistent reciprocal disk. Root the
frame at the first positive edge, with gap labels (1,0) and (0,0). -/
theorem Full.reciprocal (t : Full a b P l) : Nonempty (Reciprocal a b P l) := by
  let u := ray a b
  have hu : ‖u‖ = 1 := ray_norm t.ne
  have he : vec u ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) -
      vec u ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = ray a b := by
    rw [vec_sub]
    have one : (⟨(1 : ℝ), 0⟩ : ℂ) = 1 := rfl
    simp [vec, one, u]
  obtain ⟨n, E, p, X, Y, _, _, _, _, T⟩ := locate hu t 0 1 0 0 0 he
  let q (s : ℕ) := if s = 0 then a else p s
  refine ⟨⟨n, E, q, X, Y, u, hu, by simp [q], ?_⟩⟩
  exact T.relabel (fun s hs _ => by simp [q, hs.ne']) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.Layout.full
#print axioms GilbertPollak.Plane.Layout.leaf_work
#print axioms GilbertPollak.Plane.Reciprocal.disk
#print axioms GilbertPollak.Plane.Reciprocal.distinct
#print axioms GilbertPollak.Plane.Reciprocal.covers
#print axioms GilbertPollak.Plane.Reciprocal.work
#print axioms GilbertPollak.Plane.Full.reciprocal
