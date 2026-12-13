module

public import GPProof.Reduction

/-!
# Reciprocal coordinates and the work identity
-/

@[expose] public section

/-! ## Frame -/
section
/-! Rotated triangular-lattice coordinates for edge force vectors. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

def vec (u : ℂ) (x y : ℝ) : ℂ := u * (⟨x - y/2, rho*y⟩ : ℂ)
def dot (p q : ℂ) : ℝ := p.re*q.re + p.im*q.im

theorem vec_sub (u : ℂ) (x y a b : ℝ) :
    vec u x y - vec u a b = vec u (x-a) (y-b) := by
  unfold vec
  rw [← mul_sub]
  congr 1
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im] <;> ring

theorem vec_sq {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    ‖vec u x y‖^2 = x^2+y^2-x*y := by
  rw [vec, norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_apply]
  have h : rho^2 = 3/4 := by
    unfold rho
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  change (x-y/2)*(x-y/2) + rho*y*(rho*y) = _
  linear_combination y^2 * h

def flux (p z : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), dot (p (Network.nextMark n i) - p i) (z i)

end GilbertPollak.Plane
end
end

/-! ## Turn -/
section
/-!
One step of the reciprocal triangle construction. In the triangular lattice
the two sixty-degree rotations of (x,y) are (y,y-x) and (x-y,x).
Their sum is (x,y), and their determinant is x² + y² - xy.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane
open scoped ComplexConjugate

theorem ray_reverse (a b : ℂ) : ray b a = -ray a b := by
  rw [ray, ray, dist_comm b a, ← neg_div, neg_sub]

private theorem unit_conj {p : ℂ} (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp, one_pow, Complex.ofReal_one]

/-- Two unit complex numbers summing to a unit z have product z². -/
private theorem pair_prod {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hz : ‖z‖ = 1) (h : p + q = z) : p * q = z^2 := by
  calc
    p * q = p * q * (z * conj z) := by rw [unit_conj hz, mul_one]
    _ = z * (q * (p * conj p) + p * (q * conj q)) := by
      rw [← h, map_add]
      ring
    _ = z^2 := by rw [unit_conj hp, unit_conj hq, mul_one, mul_one, add_comm q p, h, sq]

/-- A given unit vector decomposes uniquely into two unit vectors, up to order. -/
private theorem unique_pair {p q r s z : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hz : ‖z‖ = 1)
    (h : p + q = z) (h' : r + s = z) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  have hsum : p + q = r + s := h.trans h'.symm
  have hprod : p * q = r * s := (pair_prod hp hq hz h).trans (pair_prod hr hs hz h').symm
  have he : (r - p) * (r - q) = 0 := by
    calc
      _ = r*r - r*(p+q) + p*q := by ring
      _ = 0 := by rw [hsum, hprod]; ring
  rcases mul_eq_zero.mp he with he | he
  · have hrp := sub_eq_zero.mp he
    rw [hrp] at hsum
    exact Or.inl ⟨hrp, (add_left_cancel hsum).symm⟩
  · have hrq := sub_eq_zero.mp he
    rw [hrq, add_comm p q] at hsum
    exact Or.inr ⟨hrq, (add_left_cancel hsum).symm⟩

/-- Split a prescribed incoming lattice direction at a balanced junction.
The determinant fixes the order of the two new sides, while the two
outgoing branches may be assigned to these sides in either order. -/
theorem reciprocal_split {a b c d u : ℂ} {xi yi xj yj : ℤ}
    (hu : ‖u‖ = 1) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d)
    (balance : ray b a + ray b c + ray b d = 0)
    (base : vec u xi yi - vec u xj yj = ray a b) :
    ∃ xk yk : ℤ, xi*yj - yi*xj < xi*yk - yi*xk + (xk*yj - yk*xj) ∧
      ((vec u xi yi - vec u xk yk = ray b c ∧ vec u xk yk - vec u xj yj = ray b d) ∨
       (vec u xi yi - vec u xk yk = ray b d ∧ vec u xk yk - vec u xj yj = ray b c)) := by
  let xk := xi - yi + yj
  let yk := xi - xj + yj
  have hsq : ‖vec u xi yi - vec u xj yj‖^2 = 1 := by
    rw [base, ray_norm hab, one_pow]
  rw [vec_sub, vec_sq hu] at hsq
  have hleft : ‖vec u xi yi - vec u xk yk‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_sub, vec_sq hu, one_pow, ← hsq]
    simp only [xk, yk, Int.cast_add, Int.cast_sub]
    ring
  have hright : ‖vec u xk yk - vec u xj yj‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_sub, vec_sq hu, one_pow, ← hsq]
    simp only [xk, yk, Int.cast_add, Int.cast_sub]
    ring
  refine ⟨xk, yk, ?_, ?_⟩
  · have hunit : (xi-xj)^2 + (yi-yj)^2 - (xi-xj)*(yi-yj) = 1 := by
      exact_mod_cast hsq
    apply sub_pos.mp
    calc
      (0 : ℤ) < 1 := zero_lt_one
      _ = xi*yk - yi*xk + (xk*yj - yk*xj) - (xi*yj - yi*xj) := by
        rw [← hunit]
        dsimp only [xk, yk]
        ring
  · apply unique_pair (ray_norm hbc) (ray_norm hbd) hleft hright (ray_norm hab)
    · calc
        _ = ray a b + (ray b a + ray b c + ray b d) := by rw [ray_reverse a b]; ring
        _ = _ := by rw [balance, add_zero]
    · rw [sub_add_sub_cancel, base]

end GilbertPollak.Plane
end

/-! ## Reciprocal -/
section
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
end
end

/-! ## Incidence -/
section
/-!
Incidence for an oriented polygon dissection.

The two sides of each edge are traversed in opposite directions, keeping
the face being traced on the left. On the outside the exposed sides of
gap i go backwards from the next original mark to i. One extra dart
from i to the next original mark closes that walk. The successor
permutation records just local vertex and face incidences. No geometry
or numerical cancellation is included in this hypothesis.
-/
set_option autoImplicit false

open Finset
namespace GilbertPollak.Network

variable {V A I : Type*} {n : ℕ} (G : Network V A I n)

/-- Forward and reverse sides of all edges, plus one closing dart per gap. -/
abbrev Dart := (↥G.edges ⊕ ↥G.edges) ⊕ Fin (n + 1)

def dartFrom : G.Dart → A
  | .inl (.inl e) => G.source e
  | .inl (.inr e) => G.target e
  | .inr i => G.original i

def dartTo : G.Dart → A
  | .inl (.inl e) => G.target e
  | .inl (.inr e) => G.source e
  | .inr i => G.original (nextMark n i)

/-- An actual dual node or the gap label of a closing dart. -/
def dartFace : G.Dart → V ⊕ ℕ
  | .inl (.inl e) => .inl (G.left e)
  | .inl (.inr e) => .inl (G.right e)
  | .inr i => .inr i

def onGap : V ⊕ ℕ → ℕ → Prop
  | .inl f, j => G.exterior f j
  | .inr i, j => i = j

/-- Read the successor on each face boundary, and on each reversed
exposed arc with its closing dart. Distinct exterior dual leaves may
follow one another when they belong to the same original gap. -/
def Incidence : Prop :=
  ∃ σ : Equiv.Perm G.Dart, ∀ d,
    G.dartTo d = G.dartFrom (σ d) ∧
      (G.dartFace d = G.dartFace (σ d) ∨
       ∃ j, G.onGap (G.dartFace d) j ∧ G.onGap (G.dartFace (σ d)) j)

namespace Incidence
variable {G} {R : Type*}

private theorem value_on_gap (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j)
    (a : V ⊕ ℕ) (j : ℕ) (ha : G.onGap a j) : Sum.elim φ z a = z j := by
  cases a with
  | inl f => exact hz f j ha
  | inr i => exact congrArg z ha

variable [CommRing R]

private theorem closed_sum (h : G.Incidence)
    (p : A → R) (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j) :
    ∑ d : G.Dart, (p (G.dartFrom d) - p (G.dartTo d)) *
      Sum.elim φ z (G.dartFace d) = 0 := by
  obtain ⟨σ, hs⟩ := h
  let w (d : G.Dart) := Sum.elim φ z (G.dartFace d)
  have hw (d : G.Dart) : w d = w (σ d) := by
    rcases (hs d).2 with he | ⟨j, h₁, h₂⟩
    · exact congrArg (Sum.elim φ z) he
    · exact (value_on_gap φ z hz _ j h₁).trans (value_on_gap φ z hz _ j h₂).symm
  simp only [sub_mul, sum_sub_distrib]
  apply sub_eq_zero.mpr
  symm
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun d => p (G.dartFrom d) * w d))
  apply sum_congr rfl
  intro d _
  exact congrArg₂ (· * ·) (congrArg p (hs d).1) (hw d)

/-- Discrete integration by parts. The right side counts each gap once,
even when its exposed arc contains additional copies of terminals. -/
theorem sum_eq (h : G.Incidence) (p : A → R) (φ : V → R) (z : ℕ → R)
    (hz : ∀ f j, G.exterior f j → φ f = z j) :
    ∑ e ∈ G.edges, (p (G.source e) - p (G.target e)) *
      (φ (G.left e) - φ (G.right e)) =
    ∑ i ∈ range (n + 1), (p (G.original (nextMark n i)) - p (G.original i)) * z i := by
  have H := closed_sum h p φ z hz
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at H
  simp only [dartFrom, dartTo, dartFace, Sum.elim_inl, Sum.elim_inr] at H
  have he := eq_neg_of_add_eq_zero_left H
  rw [← sum_add_distrib, ← sum_neg_distrib] at he
  rw [← sum_coe_sort, ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro e _
    ring
  · apply sum_congr rfl
    intro i _
    ring

/-- A single exterior gap selected by an integer-valued potential gives
the incidence identity used in the connectivity argument. -/
theorem stokes (h : G.Incidence) : G.Stokes := by
  intro k hk χ ψ hψ
  rw [h.sum_eq χ ψ (fun j => if k = j then 1 else 0) hψ]
  have hm : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [sum_eq_single_of_mem k hm]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

end Incidence
end GilbertPollak.Network
end

/-! ## TreeLift -/
section
/-!
A lift of a real two-coordinate potential on a rooted split dual.
We integrate one scalar correction along parent paths. This makes the
middle of the three coordinate differences zero on every dual edge.
-/
set_option autoImplicit false

namespace GilbertPollak

variable {V A I : Type*} {n : ℕ}

/-- Every dual edge joins a vertex to its parent, with either orientation
permitted. A rooted forest also suffices for the lifting argument. -/
def Network.RootedDual (G : Network V A I n) : Prop :=
  ∃ (parent : V → V) (depth : V → ℕ), ∀ e ∈ G.edges,
    (parent (G.left e) = G.right e ∧ depth (G.left e) = depth (G.right e) + 1) ∨
    (parent (G.right e) = G.left e ∧ depth (G.right e) = depth (G.left e) + 1)

/-- The median of a, b and zero. The two terms handle positive and negative
medians respectively. This expression makes reversal of an edge immediate. -/
private noncomputable def middle (a b : ℝ) : ℝ :=
  max 0 (min a b) - max 0 (min (-a) (-b))

private theorem middle_reverse (a b c d : ℝ) :
    middle (a - b) (c - d) = -middle (b - a) (d - c) := by
  simp only [middle, neg_sub]

private noncomputable def correction (parent : V → V) (x y : V → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | k + 1, f => correction parent x y k (parent f) -
      middle (x f - x (parent f)) (y f - y (parent f))

private theorem correction_exists (G : Network V A I n) (x y : V → ℝ)
    (hG : G.RootedDual) :
    ∃ t : V → ℝ, ∀ e ∈ G.edges, t (G.left e) - t (G.right e) =
      -middle (x (G.left e) - x (G.right e)) (y (G.left e) - y (G.right e)) := by
  obtain ⟨parent, depth, h⟩ := hG
  refine ⟨fun f => correction parent x y (depth f) f, ?_⟩
  intro e he
  dsimp only
  rcases h e he with ⟨hp, hd⟩ | ⟨hp, hd⟩
  · rw [hd, correction, hp]
    ring
  · rw [hd, correction, hp, middle_reverse (x (G.right e)) (x (G.left e))]
    ring

/-- Local output for a single edge with projected coordinates a and b. -/
private def EdgeLift (D : Fin 3 → ℝ) (a b : ℝ) (hi lo : Fin 3) : Prop :=
  0 ≤ D hi ∧ D lo ≤ 0 ∧ (∀ i, i = hi ∨ i = lo ∨ D i = 0) ∧
    (D hi)^2 + (D lo)^2 - D hi * D lo = a^2 + b^2 - a*b

private theorem ordered_edge (D : Fin 3 → ℝ) (i j : Fin 3) {a b : ℝ}
    (hab : a ≤ b) (hi : D i = a - middle a b) (hj : D j = b - middle a b)
    (hz : D 2 = -middle a b) (hall : ∀ k : Fin 3, k = i ∨ k = j ∨ k = 2) :
    ∃ high low, EdgeLift D a b high low := by
  have hm : middle a b = max 0 a - max 0 (-b) := by
    rw [middle, min_eq_left hab, min_eq_right (neg_le_neg hab)]
  rcases le_total b 0 with hb | hb
  · have h : middle a b = b := by
      rw [hm, max_eq_left (hab.trans hb), max_eq_right (neg_nonneg.mpr hb)]
      ring
    rw [h] at hi hj hz
    refine ⟨2, i, ?_, ?_, ?_, ?_⟩
    · rw [hz]
      exact neg_nonneg.mpr hb
    · rw [hi]
      exact sub_nonpos.mpr hab
    · intro k
      rcases hall k with rfl | rfl | hk
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hj.trans (sub_self b)))
      · exact Or.inl hk
    · rw [hz, hi]
      ring
  rcases le_total a 0 with ha | ha
  · have h : middle a b = 0 := by
      rw [hm, max_eq_left ha, max_eq_left (neg_nonpos.mpr hb), sub_self]
    rw [h, sub_zero] at hi hj
    rw [h, neg_zero] at hz
    refine ⟨j, i, ?_, ?_, ?_, ?_⟩
    · rw [hj]
      exact hb
    · rw [hi]
      exact ha
    · intro k
      rcases hall k with hk | hk | hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inl hk
      · exact Or.inr (Or.inr (hk ▸ hz))
    · rw [hj, hi]
      ring
  · have h : middle a b = a := by
      rw [hm, max_eq_right ha, max_eq_left (neg_nonpos.mpr hb), sub_zero]
    rw [h] at hi hj hz
    refine ⟨j, 2, ?_, ?_, ?_, ?_⟩
    · rw [hj]
      exact sub_nonneg.mpr hab
    · rw [hz]
      exact neg_nonpos.mpr ha
    · intro k
      rcases hall k with rfl | hk | hk
      · exact Or.inr (Or.inr (hi.trans (sub_self a)))
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · rw [hj, hz]
      ring

private theorem sorted_edge (D : Fin 3 → ℝ) (a b : ℝ)
    (ha : D 0 = a - middle a b) (hb : D 1 = b - middle a b)
    (hz : D 2 = -middle a b) :
    ∃ high low, EdgeLift D a b high low := by
  rcases le_total a b with h | h
  · exact ordered_edge D 0 1 h ha hb hz (by intro k; omega)
  · have hs : middle a b = middle b a := by
      rw [middle, middle, min_comm a b, min_comm (-a) (-b)]
    rw [hs] at ha hb hz
    obtain ⟨high, low, hp, hn, hr, hq⟩ := ordered_edge D 1 0 h hb ha hz (by intro k; omega)
    refine ⟨high, low, hp, hn, hr, ?_⟩
    rw [hq]
    ring

/-- Lift any two real coordinate potentials on a rooted dual, retaining
the projected squared norm on every edge and producing the sign and
zero-coordinate conditions for common-shift rounding. -/
theorem tree_lift (G : Network V A I n) (x y : V → ℝ) (hG : G.RootedDual) :
    ∃ Z : Lift V, ∃ B : Sorted G Z, coord Z 0 = x ∧ coord Z 1 = y ∧
      ∀ e ∈ G.edges,
        (B.highL e - B.highR e)^2 + (B.lowL e - B.lowR e)^2 -
          (B.highL e - B.highR e) * (B.lowL e - B.lowR e) =
        (x (G.left e) - x (G.right e))^2 + (y (G.left e) - y (G.right e))^2 -
          (x (G.left e) - x (G.right e)) * (y (G.left e) - y (G.right e)) := by
  obtain ⟨t, ht⟩ := correction_exists G x y hG
  let Z : Lift V := fun f i =>
    if i = 0 then x f + t f else if i = 1 then y f + t f else t f
  have z0 (f : V) : Z f 0 = x f + t f := by simp [Z]
  have z1 (f : V) : Z f 1 = y f + t f := by simp [Z]
  have z2 (f : V) : Z f 2 = t f := by simp [Z]
  let D (e : I) (i : Fin 3) := Z (G.left e) i - Z (G.right e) i
  have hedges (e : I) (he : e ∈ G.edges) :
      ∃ high low, EdgeLift (D e) (x (G.left e) - x (G.right e))
        (y (G.left e) - y (G.right e)) high low := by
    apply sorted_edge
    · simp only [D, z0]
      linarith only [ht e he]
    · simp only [D, z1]
      linarith only [ht e he]
    · simp only [D, z2]
      exact ht e he
  choose! high low h using hedges
  let B : Sorted G Z := {
    hi := high
    lo := low
    pos := fun e he => (h e he).1
    neg := fun e he => (h e he).2.1
    rest := by
      intro e he i
      rcases (h e he).2.2.1 i with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (sub_eq_zero.mp h'))
  }
  refine ⟨Z, B, ?_, ?_, fun e he => (h e he).2.2.2⟩
  · funext f
    rw [coord, z0, z2, add_sub_cancel_right]
  · funext f
    rw [coord, z1, z2, add_sub_cancel_right]

end GilbertPollak
end

/-! ## Work -/
section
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
end
end
