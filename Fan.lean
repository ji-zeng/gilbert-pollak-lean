import Fill

/-!
Angular subdivision in a triangulated cap. An incidence is recorded at
a bank slot, so a separate occurrence with the same developed coordinate
does not contribute a spurious triangle. At a positive bank turn, the
closed sectors of the incident triangles cover the ordinary convex
sector exactly, with disjoint open interiors.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

variable {a b c d z t : ℂ} {P : Finset ℂ} {S : Set ℂ} {L K : List ℂ}

def ClosedAngle (a b c x : ℂ) : Prop := 0 ≤ area a b x ∧ 0 ≤ area b c x

private theorem split_sector (turn : 0 < area a b c) (inside : InAngle a b c z) (x : ℂ) :
    ClosedAngle a b c x ↔ ClosedAngle a b z x ∨ ClosedAngle z b c x := by
  have det : area a b x * area b c z =
      area a b z * area b c x + area a b c * area z b x := by
    simp only [area, wedge, Complex.sub_re, Complex.sub_im]
    ring
  unfold ClosedAngle
  rw [reverse b z x, neg_nonneg]
  constructor
  · intro h
    rcases le_total (area z b x) 0 with h' | h'
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr ⟨h', h.2⟩
  · rintro (⟨ha,hz⟩ | ⟨hz,hc⟩)
    · refine ⟨ha, nonneg_of_mul_nonneg_right ?_ inside.1⟩
      linarith only [det, mul_nonneg ha inside.2.le, mul_nonpos_of_nonneg_of_nonpos turn.le hz]
    · refine ⟨nonneg_of_mul_nonneg_left ?_ inside.2, hc⟩
      rw [det]
      exact add_nonneg (mul_nonneg inside.1.le hc) (mul_nonneg turn.le hz)

/-- Triples are cyclically rotated to put the bank vertex in the middle.
The first triangle touches the incoming edge. Each cut adds one sector
along the incoming ray of the remaining fan. -/
inductive Fan : ℂ → ℂ → ℂ → List (ℂ × ℂ × ℂ) → Prop
  | whole {a b c : ℂ} (turn : 0 < area a b c) : Fan a b c [(a,b,c)]
  | cut {a b c z : ℂ} {F : List (ℂ × ℂ × ℂ)} (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Fan z b c F) : Fan a b c ((a,b,z)::F)

variable {F : List (ℂ × ℂ × ℂ)}

theorem Fan.positive (h : Fan a b c F) :
    ∀ q ∈ F, q.2.1 = b ∧ 0 < area q.1 q.2.1 q.2.2 := by
  induction h with
  | whole turn => simp [turn]
  | cut _ inside _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨rfl, inside.1⟩
    · exact ih q hq

theorem Fan.covers (h : Fan a b c F) (x : ℂ) :
    ClosedAngle a b c x ↔ ∃ q ∈ F, ClosedAngle q.1 q.2.1 q.2.2 x := by
  induction h with
  | whole => simp
  | cut turn inside _ ih =>
    rw [split_sector turn inside, ih]
    simp

theorem Fan.disjoint (h : Fan a b c F) :
    F.Pairwise (fun q r => ∀ x, InAngle q.1 q.2.1 q.2.2 x → ¬ InAngle r.1 r.2.1 r.2.2 x) := by
  induction h with
  | whole => simp
  | @cut a b c z F _ _ rest ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro q hq x hx hy
    have hw := (rest.covers x).mpr ⟨q, hq, hy.1.le, hy.2.le⟩
    have hpos : 0 < area b z x := hx.2
    rw [reverse b z x] at hpos
    exact (not_lt_of_ge hw.1) (neg_pos.mp hpos)

/-- A data-valued copy of the four gluing operations of Fill. We keep
the residual triangulation, including a possible final closed triangle. -/
inductive Triangulation (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → List ℂ → Type
  | triangle {a b c : ℂ} (turn : 0 < area a b c) :
      Triangulation P a b [c] c [c]
  | loop {a b c : ℂ} (turn : 0 < area a b c) :
      Triangulation P a b [c,a] a []
  | clip {a b c t : ℂ} {K L : List ℂ} (turn : 0 < area a b c)
      (rest : Triangulation P a c L t K) : Triangulation P a b (c::L) t K
  | insert {a b c z t : ℂ} {K L : List ℂ} (mark : z ∈ P) (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Triangulation P z b (c::L) t K) :
      Triangulation P a b (c::L) t (z::K)

theorem Fill.triangulation (h : Fill P a b L t K) : Nonempty (Triangulation P a b L t K) := by
  induction h with
  | triangle turn => exact ⟨.triangle turn⟩
  | loop turn => exact ⟨.loop turn⟩
  | clip turn _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨.clip turn T⟩
  | insert mark turn inside _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨.insert mark turn inside T⟩

theorem Triangulation.fill (T : Triangulation P a b L t K) : Fill P a b L t K := by
  induction T with
  | triangle turn => exact .triangle turn
  | loop turn => exact .loop turn
  | clip turn _ ih => exact .clip turn ih
  | insert mark turn inside _ ih => exact .insert mark turn inside ih

/-- Slot zero is b. A clip removes that slot, adding the clipped triangle
at both b and c. An insertion leaves the slots fixed and adds a triangle
only at b. In the closed case the last a is the initial vertex. -/
def Triangulation.incident {a b t : ℂ} {L K : List ℂ}
    (T : Triangulation P a b L t K) : ℕ → List (ℂ × ℂ × ℂ) :=
  match T with
  | @Triangulation.triangle _ a b c _ => fun
    | 0 => [(a,b,c)]
    | _+1 => []
  | @Triangulation.loop _ a b c _ => fun
    | 0 => [(a,b,c)]
    | 1 => [(b,c,a)]
    | _+2 => []
  | @Triangulation.clip _ a b c _ _ _ _ rest => fun
    | 0 => [(a,b,c)]
    | 1 => (b,c,a) :: rest.incident 0
    | n+2 => rest.incident (n+1)
  | @Triangulation.insert _ a b _ z _ _ _ _ _ _ rest => fun
    | 0 => (a,b,z) :: rest.incident 0
    | n+1 => rest.incident (n+1)

/-- Strict positive turns at every internal vertex of a bank. -/
def BankTurns : ℂ → ℂ → List ℂ → Prop
  | _, _, [] => True
  | a, b, c::L => 0 < area a b c ∧ BankTurns b c L

theorem Trail.bankTurns (h : Trail S P a b L t) : BankTurns a b L := by
  induction h with
  | last => trivial
  | step _ corner _ ih => exact ⟨corner.turn, ih⟩

/-- Check all internal slots against their incoming and outgoing edges. -/
def BankFans : ℂ → ℂ → List ℂ → (ℕ → List (ℂ × ℂ × ℂ)) → Prop
  | _, _, [], _ => True
  | a, b, c::L, f => Fan a b c (f 0) ∧ BankFans b c L (fun i => f (i+1))

theorem BankFans.at_slot {f : ℕ → List (ℂ × ℂ × ℂ)} {u v w : ℂ} {M : List ℂ}
    (h : BankFans a b L f) (i : ℕ) (slot : (a::b::L).drop i = u::v::w::M) :
    Fan u v w (f i) := by
  induction i generalizing a b L f with
  | zero =>
    cases L with
    | nil => simp at slot
    | cons c L =>
      simp only [List.drop_zero, List.cons.injEq] at slot
      obtain ⟨rfl, rfl, rfl, rfl⟩ := slot
      exact h.1
  | succ i ih =>
    cases L with
    | nil =>
      have hn := congrArg List.length slot
      simp only [List.length_drop, List.length_cons, List.length_nil] at hn
      omega
    | cons c L => exact ih (a := b) (b := c) (L := L) (f := fun j => f (j+1)) h.2 slot

theorem Triangulation.front (T : Triangulation P a b (c::L) t K) : 0 < area a b c := by
  cases T with
  | triangle turn | loop turn | clip turn _ | insert _ turn _ _ => exact turn

/-- In the clip case the old turn b,c,d is split by ca. The two
strict inequalities follow from the clipped triangle and the first
triangle of the remainder. No tree-edge hypothesis on ac is needed. -/
theorem Triangulation.fans (T : Triangulation P a b L t K) (h : BankTurns a b L) :
    BankFans a b L T.incident := by
  induction T with
  | triangle turn => exact ⟨.whole turn, trivial⟩
  | @loop a b c turn =>
    exact ⟨.whole turn, .whole (by rw [← cycle a b c]; exact turn), trivial⟩
  | @clip a b c t K L turn rest ih =>
    cases L with
    | nil => cases rest
    | cons d L =>
      have h' : BankTurns b c (d::L) := h.2
      have g := ih ⟨rest.front, h'.2⟩
      have cut : InAngle b c d a := by
        unfold InAngle
        rw [← cycle a b c, ← cycle a c d]
        exact ⟨turn, rest.front⟩
      exact ⟨.whole turn, .cut h'.1 cut g.1, g.2⟩
  | insert _ turn inside rest ih =>
    have g := ih ⟨rest.front, h.2⟩
    exact ⟨.cut turn inside g.1, g.2⟩

theorem Fill.fans (h : Fill P a b L t K) (bank : Trail S P a b L t) :
    ∃ T : Triangulation P a b L t K, BankFans a b L T.incident := by
  obtain ⟨T⟩ := h.triangulation
  exact ⟨T, T.fans bank.bankTurns⟩

/-- Every consecutive triple of the original bank has the fan of
triangles at that particular occurrence of its middle vertex. -/
theorem Triangulation.fan_at {u v w : ℂ} {M : List ℂ} (T : Triangulation P a b L t K)
    (bank : Trail S P a b L t) (i : ℕ) (slot : (a::b::L).drop i = u::v::w::M) :
    Fan u v w (T.incident i) :=
  (T.fans bank.bankTurns).at_slot i slot

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Fan.positive
#print axioms GilbertPollak.Plane.Gap.Fan.covers
#print axioms GilbertPollak.Plane.Gap.Fan.disjoint
#print axioms GilbertPollak.Plane.Gap.Triangulation.fans
#print axioms GilbertPollak.Plane.Gap.Fill.fans
#print axioms GilbertPollak.Plane.Gap.Triangulation.fan_at
