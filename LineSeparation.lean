import TwoDirections
import CommonShift

/-!
The scalar line argument and local persistence.
The inputs describe the traces of the initial function along straight
segments. The construction of these segments in a flat disk belongs to
the geometric part of the proof.
-/

set_option autoImplicit false
namespace GilbertPollak.Rows

variable {E : Edges} {X : ℕ → ℤ} {a b c : ℕ}

theorem Along.append (p : Along E X a b) (q : Along E X b c) : Along E X a c := by
  induction q with
  | start => exact p
  | step _ e h₁ h₂ ih => exact .step ih e h₁ h₂

theorem Along.reverse (p : Along E X a b) : Along E X b a := by
  induction p with
  | start => exact .start
  | step _ e h₁ h₂ ih => exact Along.append (.step .start e.symm h₂ h₁) ih

/-- A list of the initial gaps seen along one maximal straight line.
An interval on a tree edge may use either of its incident labels.
n is the last index of the list, so the list is never empty. -/
structure Trace (E : Edges) (X : ℕ → ℤ) where
  n : ℕ
  cell : ℕ → ℕ
  adjacent : ∀ i < n, cell i = cell (i+1) ∨ E (cell i) (cell (i+1)) ∨ E (cell (i+1)) (cell i)
  ordered : ∀ i j, i ≤ j → j ≤ n → X (cell i) ≤ X (cell j)
  small : ∀ i < n, X (cell (i+1)) ≤ X (cell i) + 1

def Trace.meets (L : Trace E X) (v : ℕ) : Prop :=
  ∃ i ≤ L.n, L.cell i = v

def centered (X : ℕ → ℤ) (m : ℤ) (v : ℕ) := X v - m

def Trace.hits (L : Trace E X) (m : ℤ) (v : ℕ) : Prop :=
  L.meets v ∧ X v = m

/-- Heights at a point and the two boundary endpoints of a line.
The inequalities are the lower supports from the initial and final
affine pieces of u₀, and the two support inequalities for u at the point.
The positive distances are measured from that point toward each end. -/
def Trace.supports (L : Trace E X) (s : ℝ) : Prop :=
  ∃ l r A B low high : ℝ, 0 < l ∧ 0 < r ∧ low ≤ high ∧
    A + (X (L.cell 0) : ℝ) * l ≤ low ∧
    B - (X (L.cell L.n) : ℝ) * r ≤ low ∧
    high - s * l ≤ A ∧ high + s * r ≤ B

theorem Trace.bracket {L : Trace E X} {s : ℝ} {m : ℤ}
    (h : L.supports s) (hs : |s - m| < 1) :
    X (L.cell 0) ≤ m ∧ m ≤ X (L.cell L.n) := by
  obtain ⟨l, r, A, B, low, high, hl, hr, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
  have ha : (X (L.cell 0) : ℝ) ≤ s :=
    le_of_mul_le_mul_right (by linarith) hl
  have hb : s ≤ (X (L.cell L.n) : ℝ) :=
    le_of_mul_le_mul_right (by linarith) hr
  have hf : (X (L.cell 0) : ℝ) < (m : ℝ) + 1 := by linarith
  have hg : (m : ℝ) < (X (L.cell L.n) : ℝ) + 1 := by linarith
  have hf' : X (L.cell 0) < m + 1 := by exact_mod_cast hf
  have hg' : m < X (L.cell L.n) + 1 := by exact_mod_cast hg
  omega

theorem Trace.has_hit {L : Trace E X} {s : ℝ} {m : ℤ}
    (h : L.supports s) (hs : |s - m| < 1) : ∃ v, L.hits m v := by
  obtain ⟨hl, hr⟩ := Trace.bracket h hs
  have H (j : ℕ) (hj : j ≤ L.n) (hm : m ≤ X (L.cell j)) : ∃ v, L.hits m v := by
    induction j with
    | zero => exact ⟨_, ⟨0, hj, rfl⟩, by omega⟩
    | succ j ih =>
      by_cases h' : m ≤ X (L.cell j)
      · exact ih (by omega) h'
      · have := L.small j (by omega)
        exact ⟨_, ⟨j+1, hj, rfl⟩, by omega⟩
  exact H L.n le_rfl hr

private theorem Trace.forward {L : Trace E X} {m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.n)
    (hi0 : X (L.cell i) = m) (hj0 : X (L.cell j) = m) :
    Along E (centered X m) (L.cell i) (L.cell j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .start
  | succ j hij ih =>
    have h₁ := L.ordered i j hij (by omega)
    have h₂ := L.ordered j (j+1) (by omega) hj
    have hz : X (L.cell j) = m := by omega
    have p := ih (by omega) hz
    rcases L.adjacent j (by omega) with he | he
    · rwa [← he]
    · exact .step p he (by simp [centered, hz]) (by simp [centered, hj0])

theorem Trace.same_row {L : Trace E X} {m : ℤ}
    (ha : L.hits m a) (hb : L.hits m b) : Along E (centered X m) a b := by
  obtain ⟨⟨i, hi, rfl⟩, hia⟩ := ha
  obtain ⟨⟨j, hj, rfl⟩, hjb⟩ := hb
  rcases le_total i j with h | h
  · exact Trace.forward h hj hia hjb
  · exact (Trace.forward h hi hjb hia).reverse

/-- Local constancy on the real line, in just the form used below.
The schedules used on a path are extended constantly past its ends. -/
private theorem across_unit {P : ℝ → Prop} (h0 : P 0)
    (hc : ∀ t, ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d → (P s ↔ P t)) : P 1 := by
  let S := {t : ℝ | t ≤ 1 ∧ P t}
  have Sne : S.Nonempty := ⟨0, zero_le_one, h0⟩
  have Sup : ∀ t ∈ S, t ≤ (1 : ℝ) := fun _ h => h.1
  have bound : BddAbove S := ⟨1, Sup⟩
  have hsup := csSup_le Sne Sup
  obtain ⟨d, hd, hc'⟩ := hc (sSup S)
  obtain ⟨a, ha, hal⟩ := exists_lt_of_lt_csSup Sne (show sSup S - d < sSup S by linarith)
  have hau := le_csSup bound ha
  have hP := (hc' a (by rw [abs_lt]; constructor <;> linarith)).mp ha.2
  by_cases he : sSup S = 1
  · rwa [← he]
  · have hlt' := lt_of_le_of_ne hsup he
    let e := min (d / 2) ((1 - sSup S) / 2)
    have hpos : 0 < e := lt_min (by linarith) (by linarith)
    have hlt : e ≤ d / 2 := min_le_left _ _
    have hhi : e ≤ (1 - sSup S) / 2 := min_le_right _ _
    have ht : sSup S + e ∈ S :=
      ⟨by linarith, (hc' _ (by rw [abs_lt]; constructor <;> linarith)).mpr hP⟩
    have := le_csSup bound ht
    linarith

/-- Persistence supplied by translating a compact interior subsegment.
Only a move across one parallel tree edge is allowed, and it has to
preserve the unshifted integer index. -/
def Stable (L : ℝ → Trace E X) : Prop :=
  ∀ t v, (L t).meets v → ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d →
    ∃ w, (L s).meets w ∧ X w = X v ∧ (v = w ∨ E v w ∨ E w v)

/-- Algebraic and continuity part of the straight-line separation lemma. -/
theorem line_separation {L : ℝ → Trace E X} {m : ℤ}
    (h : ∀ t, ∃ s, (L t).supports s ∧ |s - m| < 1)
    (hs : Stable L) (ha : (L 0).hits m a) (hb : (L 1).hits m b) :
    Along E (centered X m) a b := by
  let P (t : ℝ) := ∃ v, (L t).hits m v ∧ Along E (centered X m) a v
  have P0 : P 0 := ⟨a, ha, .start⟩
  have hc : ∀ t, ∃ d : ℝ, 0 < d ∧ ∀ s, |s-t| < d → (P s ↔ P t) := by
    intro t
    obtain ⟨r, hr, hm⟩ := h t
    obtain ⟨v, hv⟩ := Trace.has_hit hr hm
    obtain ⟨d, hd, hst⟩ := hs t v hv.1
    refine ⟨d, hd, ?_⟩
    intro s hdt
    obtain ⟨w, hw, hEq, he⟩ := hst s hdt
    have hw' : (L s).hits m w := ⟨hw, hEq.trans hv.2⟩
    have step : Along E (centered X m) v w := by
      rcases he with he | he
      · rw [he]; exact .start
      · exact .step .start he (by simp [centered, hv.2]) (by simp [centered, hw'.2])
    constructor
    · rintro ⟨k, hk, p⟩
      exact ⟨v, hv, (p.append (Trace.same_row hk hw')).append step.reverse⟩
    · rintro ⟨k, hk, p⟩
      exact ⟨w, hw', (p.append (Trace.same_row hk hv)).append step⟩
  obtain ⟨v, hv, p⟩ := across_unit P0 hc
  exact p.append (Trace.same_row hv hb)

end GilbertPollak.Rows

#print axioms GilbertPollak.Rows.line_separation
