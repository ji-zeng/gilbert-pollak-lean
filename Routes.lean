import BankTrail

/-! Local order in a contour traversal. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

def Route (S : Set ℂ) (P : Finset ℂ) (a t : ℂ) : Prop :=
  ∃ (b : ℂ) (L : List ℂ), Trail S P a b L t ∧
    ∀ x ∈ (b :: L).dropLast, x ∉ P

theorem Route.neighbors {S : Set ℂ} {P : Finset ℂ} {a t : ℂ} (h : Route S P a t) :
    ∃ b, Step S P a b := by
  obtain ⟨b, L, ht, _⟩ := h
  exact ⟨b,ht.first⟩

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Route.neighbors
