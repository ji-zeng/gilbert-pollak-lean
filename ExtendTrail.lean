import BankTrail

/-! Transporting a bank past a new branch and joining consecutive banks. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S U : Set ℂ} {P Q : Finset ℂ} {a b t o : ℂ} {L : List ℂ}

private theorem away {x : ℂ} (hu : IsClosed U) (out : x ∉ U) :
    ∀ᶠ y in 𝓝 x, y ∈ S ∪ U → y ∈ S := by
  filter_upwards [hu.isOpen_compl.mem_nhds (show x ∈ Uᶜ from out)] with y hy
  exact fun h => h.resolve_right hy

theorem Step.extend (h : Step S P a b) (hu : IsClosed U)
    (meet : ∀ x ∈ S, x ∈ U → x = o) (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U)
    (endpt : o ∈ P) : Step (S ∪ U) Q a b := by
  have out (x : ℂ) (hx : x ∈ openSegment ℝ a b) : x ∉ U := by
    intro hxu
    have eq := meet x (h.sub (openSegment_subset_segment ℝ a b hx)) hxu
    exact h.free x hx (eq.symm ▸ endpt)
  refine ⟨h.ne, fun _ hx => Or.inl (h.sub hx), ?_, ?_⟩
  · intro x hx
    filter_upwards [h.clean x hx, away (S := S) hu (out x hx)] with y hy hs
    exact fun h' => hy (hs h')
  · intro x hx hq
    exact (term x hq).elim (h.free x hx) (out x hx)

/-- The new branch meets the old tree only at a marked point. That point
may be an endpoint of the trail, but cannot be a turning vertex. -/
theorem Trail.extend (h : Trail S P a b L t) (hu : IsClosed U)
    (meet : ∀ x ∈ S, x ∈ U → x = o) (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U)
    (endpt : o ∈ P) (no : ∀ x, x ∈ L.dropLast → x ≠ o)
    (nb : b = o → L = []) : Trail (S ∪ U) Q a b L t := by
  induction h with
  | last edge => exact .last (edge.extend hu meet term endpt)
  | @step a b c t L edge corner rest ih =>
    have out : b ∉ U := fun hb =>
      List.cons_ne_nil _ _ (nb (meet b (edge.sub (right_mem_segment ℝ a b)) hb))
    have left := edge.extend hu meet term endpt
    have right := rest.first.extend hu meet term endpt
    refine .step left ⟨corner.turn, left.clean, right.clean, ?_⟩ (ih ?_ ?_)
    · filter_upwards [corner.empty, away (S := S) hu out] with y hy hs
      exact fun h' => hy (hs h')
    · intro x hx
      apply no x
      cases L with
      | nil => simp at hx
      | cons d K => exact List.mem_cons_of_mem _ hx
    · intro hc
      cases L with
      | nil => rfl
      | cons d K => exact (no c (by simp) hc).elim

/-- Joining two trails requires just the new corner at the shared end. -/
theorem Trail.concat {x y : ℂ} {K : List ℂ} (h : Trail S P a b L x)
    (g : Trail S P x y K t)
    (turn : ∀ z, (a::b::L).dropLast.getLast? = some z → Corner S z x y) :
    Trail S P a b (L ++ y::K) t := by
  induction h with
  | last edge => exact .step edge (turn _ rfl) g
  | step edge corner rest ih =>
    refine .step edge corner (ih g ?_)
    intro z hz
    apply turn z
    simpa only [List.dropLast_cons_cons, List.getLast?_cons_cons] using hz

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Step.extend
#print axioms GilbertPollak.Plane.Gap.Trail.extend
#print axioms GilbertPollak.Plane.Gap.Trail.concat
