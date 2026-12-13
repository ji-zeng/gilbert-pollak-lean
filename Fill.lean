import Routes
import ObstacleAdvance
import ObstacleChoice
import ObstacleStep
import ObstacleFlat

/-! A finite triangulation recipe for a gap. The frontier starts at a terminal
a and continues through b to c. Removing b is permitted when the new
diagonal leaves a positive angle at the next junction. Introducing
a new terminal z instead strictly decreases the set of possible pivots.
All triangle signs refer to the development. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical
variable {S : Set ℂ} {P : Finset ℂ} {a b c d t : ℂ} {L : List ℂ}

/-- Read as a stack of triangles glued along a single free edge at each
step. The outer path lists the marks following a, including its endpoint.
In a closed residual triangle the outer path has no edges. -/
inductive Fill (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → List ℂ → Prop
  | triangle {a b c : ℂ} (turn : 0 < area a b c) :
      Fill P a b [c] c [c]
  | loop {a b c : ℂ} (turn : 0 < area a b c) :
      Fill P a b [c,a] a []
  | clip {a b c t : ℂ} {K L : List ℂ} (turn : 0 < area a b c)
      (rest : Fill P a c L t K) : Fill P a b (c::L) t K
  | insert {a b c z t : ℂ} {K L : List ℂ} (mark : z ∈ P) (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Fill P z b (c::L) t K) : Fill P a b (c::L) t (z::K)

def width (P : Finset ℂ) (a b c : ℂ) := (P.filter (InAngle a b c)).card

theorem narrower {z : ℂ} (hz : z ∈ P) (inside : InAngle a b c z)
    (sub : ∀ x, InAngle z b c x → InAngle a b c x) : width P z b c < width P a b c := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,sub x h'⟩
  intro h
  have hh := (mem_filter.mp (h (mem_filter.mpr ⟨hz,inside⟩))).2.1
  simp [area,wedge] at hh

theorem fill_corner (hs : IsCompact S) (law : PeakLaw S P) (line : MaxLaw S P)
    (ha : a ∈ P) (ht : t ∈ P) (h : Corner S a b c) (tail : Trail S P b c L t)
    (free : ∀ x ∈ (c::L).dropLast, x ∉ P) :
    ∃ K, Fill P a b (c::L) t K := by
  induction L generalizing a b c with
  | nil =>
    cases tail
    exact ⟨_, .triangle h.turn⟩
  | cons d L ih =>
    cases tail with
    | step _ k rest =>
      have free' : ∀ x ∈ (d::L).dropLast, x ∉ P :=
        fun x hx => free x (by rw [List.dropLast_cons_cons]; exact List.mem_cons.mpr (Or.inr hx))
      have hd : L ≠ [] → d ∉ P := by
        intro hL
        apply free' d
        cases L with
        | nil => exact (hL rfl).elim
        | cons => simp
      generalize hw : width P a b c = n
      induction n using Nat.strong_induction_on generalizing a with
      | h n lower =>
        rcases next_move hs law line h with ⟨z,hz,hz',hn,high⟩ | ⟨clean,unmarked,blank⟩
        · obtain ⟨g,inc⟩ := pivot h hz' hn high
          obtain ⟨K,hK⟩ := lower _ ((narrower hz hz' inc).trans_eq hw) hz g rfl
          exact ⟨_, .insert hz h.turn hz' hK⟩
        rcases advance h k clean rest.first.sub blank with g | ⟨flat,_⟩
        · obtain ⟨K,hK⟩ := ih ha g rest free'
          exact ⟨_, .clip h.turn hK⟩
        obtain ⟨rfl,rfl,rfl⟩ := flat_finish ha ht h k rest clean unmarked flat hd
        exact ⟨_,.loop h.turn⟩

theorem Fill.endpoints {K : List ℂ} (f : Fill P a b L t K) (ht : t ∈ P) :
    (∀ x ∈ K, x ∈ P) ∧ (a::K).getLast? = some t := by
  induction f with
  | triangle => simp [ht]
  | loop => simp
  | clip _ _ ih => exact ih ht
  | insert mark _ _ _ ih => simpa [mark] using ih ht

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.fill_corner
#print axioms GilbertPollak.Plane.Gap.Fill.endpoints
