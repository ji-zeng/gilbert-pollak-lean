import Certificate
import Mathlib.Tactic.Choose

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

#print axioms GilbertPollak.tree_lift
