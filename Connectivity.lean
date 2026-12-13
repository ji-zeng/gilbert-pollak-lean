import LineSeparation

/-!
Interface between the traces in the physical disk and the triangulated
disk of forces. Each scalar coordinate has its own family of traces.
This module is conditional on the explicitly stated geometric interface.
-/
set_option autoImplicit false

namespace GilbertPollak.Rows
variable {E : Edges} {X Y : ℕ → ℤ} {i j : ℕ}

theorem translate (T : Disk (det X Y) i j E) (x y : ℤ) :
    Disk (det (centered X x) (centered Y y)) i j E := by
  induction T with
  | side => exact .side _
  | @split a b c _ _ _ _ hp hl hr =>
    apply Disk.split hl hr
    simp only [det, centered] at *
    linarith

variable {V : Type*} {adj : V → V → Prop} {ext : V → ℕ → Prop}
    {s : V → ℝ}

/-- The traces at dual nodes and along a physical path for each dual edge.
An exterior leaf with gap i is represented by a one-cell trace at i.
A transition uses a support from either of the two incident faces.
No claim of existence is made in this definition. -/
structure Sweep (E : Edges) (X : ℕ → ℤ) (adj : V → V → Prop)
    (ext : V → ℕ → Prop) (s : V → ℝ) where
  trace : V → Trace E X
  node : ∀ f, (trace f).supports (s f)
  outside : ∀ f i, ext f i → ∀ v, (trace f).meets v → v = i
  bridge : ∀ f g, adj f g → ∃ p : ℝ → Trace E X,
    p 0 = trace f ∧ p 1 = trace g ∧ Stable p ∧
    ∀ t, (p t).supports (s f) ∨ (p t).supports (s g)

/-- A node with a rounded scalar value has a witness on that row, which
propagates along any dual edge whose endpoint values agree. -/
theorem witnesses (S : Sweep E X adj ext s) (r : V → ℤ)
    (herr : ∀ f, |s f - r f| < 1) :
    ∃ a : V → ℕ, (∀ f, X (a f) = r f) ∧
    (∀ f i, ext f i → a f = i) ∧
    (∀ f g, adj f g → r f = r g → Along E (centered X (r f)) (a f) (a g)) := by
  have H (f : V) := Trace.has_hit (S.node f) (herr f)
  let a (f : V) := Classical.choose (H f)
  have ha (f : V) : (S.trace f).hits (r f) (a f) := Classical.choose_spec (H f)
  refine ⟨a, fun f => (ha f).2, fun f i hi => S.outside f i hi _ (ha f).1, ?_⟩
  intro f g e he
  obtain ⟨p, hp, hq, hs, hb⟩ := S.bridge f g e
  apply line_separation _ hs
  · rw [hp]
    exact ha f
  · rw [hq, he]
    exact ha g
  · intro t
    rcases hb t with h | h
    · exact ⟨s f, h, herr f⟩
    · exact ⟨s g, h, he.symm ▸ herr g⟩

def Matches (E : Edges) (X : ℕ → ℤ) (i a : ℕ) : Prop :=
  X a = X i ∧ Along E (centered X (X i)) i a

private theorem agrees {a b k : ℕ} {m : ℤ}
    (ha : X a = m) (hb : X b = m) (h : Along E (centered X m) a b) :
    Matches E X k a ↔ Matches E X k b := by
  constructor
  · rintro ⟨he, p⟩
    have hm : m = X k := ha.symm.trans he
    rw [hm] at h
    exact ⟨hb.trans hm, p.append h⟩
  · rintro ⟨he, p⟩
    have hm : m = X k := hb.symm.trans he
    rw [hm] at h
    exact ⟨ha.trans hm, p.append h.reverse⟩

/-- A scalar function on the split dual that singles out exactly one
boundary gap and is constant on all edges with unchanged rounded pair. -/
theorem distinguish {t : V → ℝ} (T : Disk (det X Y) i j E)
    (hne : ∀ a b, E a b → X a ≠ X b ∨ Y a ≠ Y b)
    (sx : Sweep E X adj ext s) (sy : Sweep E Y adj ext t)
    (r u : V → ℤ)
    (hx : ∀ f, |s f - r f| < 1) (hy : ∀ f, |t f - u f| < 1)
    (k : ℕ) :
    ∃ ψ : V → ℤ, (∀ f b, ext f b → ψ f = if k = b then 1 else 0) ∧
      (∀ f g, adj f g → r f = r g → u f = u g → ψ f = ψ g) := by
  classical
  obtain ⟨a, ha, ea, pa⟩ := witnesses sx r hx
  obtain ⟨b, hb, eb, pb⟩ := witnesses sy u hy
  let P (f : V) := Matches E X k (a f) ∧ Matches E Y k (b f)
  refine ⟨fun f => if P f then 1 else 0, ?_, ?_⟩
  · intro f l hl
    have H : P f ↔ k = l := by
      unfold P
      rw [ea _ _ hl, eb _ _ hl]
      constructor
      · rintro ⟨⟨_, px⟩, ⟨_, py⟩⟩
        apply two_directions (translate T (X k) (Y k)) _ px py
        intro a b e
        have := hne a b e
        simp only [centered]
        omega
      · rintro rfl
        exact ⟨⟨rfl, .start⟩, ⟨rfl, .start⟩⟩
    simp only [H]
  · intro f g e hr hu
    have H : P f ↔ P g := and_congr
      (agrees (ha f) ((ha g).trans hr.symm) (pa f g e hr))
      (agrees (hb f) ((hb g).trans hu.symm) (pb f g e hu))
    simp only [H]

end GilbertPollak.Rows
#print axioms GilbertPollak.Rows.distinguish
