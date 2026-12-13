import Std

/-!
Two-direction separation for any coherently oriented polygon triangulation.

Vertices are numbered consecutively around the abstract polygon.
Coordinates are integral in the two row directions after translation of
the common label to zero. The area assumption concerns only individual
triangles, not arbitrary cycles. No injectivity of the development is used.
-/

set_option autoImplicit false

namespace GilbertPollak.Rows

local notation "ℕ" => Nat
local notation "ℤ" => Int

abbrev Edges := ℕ → ℕ → Prop
abbrev Weight := ℕ → ℕ → ℤ

/-- An abstract triangulation on the interval i,...,j, including its base.
The recursion cuts off the triangle incident to the base i→j. -/
inductive Disk (D : Weight) : ℕ → ℕ → Edges → Prop
  | side (i : ℕ) : Disk D i (i+1) (fun a b => a = i ∧ b = i+1)
  | split {i k j : ℕ} {E F : Edges}
      (left : Disk D i k E) (right : Disk D k j F)
      (positive : D i j < D i k + D k j) :
      Disk D i j (fun a b => E a b ∨ F a b ∨ (a = i ∧ b = j))

variable {D z : Weight} {i k j : ℕ} {E F : Edges}

theorem Disk.lt (h : Disk D i j E) : i < j := by
  induction h with
  | side => omega
  | split _ _ _ l r => omega

theorem Disk.bounds (h : Disk D i j E) {a b : ℕ} (e : E a b) :
    i ≤ a ∧ a < b ∧ b ≤ j := by
  induction h with
  | side => omega
  | split l r _ hl hr =>
    have hik := l.lt
    have hkj := r.lt
    rcases e with e | e | e
    · have := hl e
      omega
    · have := hr e
      omega
    · omega

/-- Realizing prescribed increments z on every zero-determinant edge. -/
def Fits (D z : Weight) (E : Edges) (p : ℕ → ℤ) : Prop :=
  ∀ a b, E a b → D a b = 0 → p b - p a = z a b

def Attain (D z : Weight) (E : Edges) (i j : ℕ) (r : ℤ) : Prop :=
  ∃ p, Fits D z E p ∧ p j - p i = r

theorem join (l : Disk D i k E) (r : Disk D k j F) {s t : ℤ}
    (ls : Attain D z E i k s) (rt : Attain D z F k j t)
    (base : D i j = 0 → s + t = z i j) :
    Attain D z (fun a b => E a b ∨ F a b ∨ (a = i ∧ b = j)) i j (s+t) := by
  obtain ⟨p, hp, hs⟩ := ls
  obtain ⟨q, hq, ht⟩ := rt
  let m := fun a => if a ≤ k then p a else q a - q k + p k
  have east (a : ℕ) (ha : k ≤ a) : m a = q a - q k + p k := by
    by_cases h : a ≤ k
    · have h' : a = k := by omega
      subst a
      simp [m]
    · simp [m, h]
  have west (a : ℕ) (ha : a ≤ k) : m a = p a := by simp [m, ha]
  have total : m j - m i = s + t := by
    rw [east j (Nat.le_of_lt r.lt), west i (Nat.le_of_lt l.lt)]
    omega
  refine ⟨m, ?_, total⟩
  intro a b e h
  rcases e with e | e | ⟨rfl, rfl⟩
  · have := l.bounds e
    rw [west b (by omega), west a (by omega)]
    exact hp a b e h
  · have := r.bounds e
    rw [east b (by omega), east a (by omega)]
    have := hq a b e h
    omega
  · exact total.trans (base h)

/-- Zero-determinant edges admit arbitrary increments. If the determinant
of the base is positive, the base difference is also freely specifiable. -/
theorem flexible (h : Disk D i j E) (z : Weight) :
    (∃ s, Attain D z E i j s) ∧ (0 < D i j → ∀ s, Attain D z E i j s) := by
  induction h with
  | side a =>
    have H (s : ℤ) (hs : D a (a+1) = 0 → s = z a (a+1)) :
        Attain D z (fun b c => b = a ∧ c = a+1) a (a+1) s := by
      refine ⟨fun b => if b = a then 0 else s, ?_, by simp⟩
      intro b c e he
      rcases e with ⟨rfl, rfl⟩
      simpa using hs he
    exact ⟨⟨_, H _ (fun _ => rfl)⟩, fun h s => H s (by omega)⟩
  | @split a b c E F l r h hl hr =>
    obtain ⟨⟨x, hx⟩, pl⟩ := hl
    obtain ⟨⟨y, hy⟩, pr⟩ := hr
    let G : Edges := fun u v => E u v ∨ F u v ∨ (u = a ∧ v = c)
    have H (s : ℤ) (hs : D a c = 0 → s = z a c) (hn : 0 ≤ D a c) :
        Attain D z G a c s := by
      by_cases hp : 0 < D a b
      · have A := join l r (pl hp (s-y)) hy (by intro he; have := hs he; omega)
        rw [show s - y + y = s by omega] at A
        exact A
      · have hp' : 0 < D b c := by omega
        have A := join l r hx (pr hp' (s-x)) (by intro he; have := hs he; omega)
        rw [show x + (s-x) = s by omega] at A
        exact A
    constructor
    · by_cases he : D a c = 0
      · exact ⟨_, H _ (fun _ => rfl) (by omega)⟩
      · exact ⟨_, join l r hx hy (by intro h0; contradiction)⟩
    · exact fun hp s => H s (by omega) (by omega)

/-- Reachability along edges whose two ends lie on a particular row. -/
inductive Along (E : Edges) (X : ℕ → ℤ) (a : ℕ) : ℕ → Prop
  | start : Along E X a a
  | step {b c : ℕ} (p : Along E X a b) (e : E b c ∨ E c b)
      (hb : X b = 0) (hc : X c = 0) : Along E X a c

theorem Along.constant {X : ℕ → ℤ} {a b : ℕ} (p : Along E X a b) (f : ℕ → ℤ)
    (h : ∀ u v, E u v → X u = 0 → X v = 0 → f u = f v) : f a = f b := by
  induction p with
  | start => rfl
  | step _ e hb hc ih =>
    apply ih.trans
    rcases e with e | e
    · exact h _ _ e hb hc
    · exact (h _ _ e hc hb).symm

def det (X Y : ℕ → ℤ) (a b : ℕ) : ℤ := X a * Y b - Y a * X b

/-- Two paths on different rows through the origin cannot join the same
two distinct vertices, provided no edge develops to a point. -/
theorem two_directions {X Y : ℕ → ℤ} (T : Disk (det X Y) i j E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    {a b : ℕ} (px : Along E X a b) (py : Along E Y a b) : a = b := by
  let z : Weight := fun u v => if Y u = 0 ∧ Y v = 0 then (v : ℤ) - u else 0
  obtain ⟨_, f, hf, _⟩ := (flexible T z).1
  have hx : f a = f b := by
    apply px.constant
    intro u v e hu hv
    have hg : ¬ (Y u = 0 ∧ Y v = 0) := by
      have := hne u v e
      omega
    have hd := hf u v e (by simp [det, hu, hv])
    simp [z, hg] at hd
    omega
  have hy : f a - a = f b - b := by
    apply py.constant (fun v => f v - v)
    intro u v e hu hv
    have hd := hf u v e (by simp [det, hu, hv])
    simp [z, hu, hv] at hd
    omega
  omega

end GilbertPollak.Rows

#print axioms GilbertPollak.Rows.two_directions
