import Axes

/-!
Straight lines on an intrinsic surface in the two rotated coordinate
frames. The selected closed gaps may have several sheets. We use only
the local structure of those gaps along the maximal segments.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type*} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D}

structure Direction (R : Reciprocal a b P l) where
  d : ℂ
  unit : ‖d‖ = 1
  select : ℝ → ℝ → ℝ
  slope : ∀ x y, form R.u x y d = select x y
  index : ℕ → ℤ
  intSlope : ∀ i, select (R.X i) (R.Y i) = (index i : ℝ)
  jump : ∀ i j, R.E i j → |index i - index j| ≤ 1

def Reciprocal.firstAxis (R : Reciprocal a b P l) : Direction R where
  d := vec R.u 0 (-1)
  unit := by
    have H := vec_sq R.hu 0 (-1)
    nlinarith [norm_nonneg (vec R.u 0 (-1))]
  select := fun x _ => x
  slope := form_x R.hu
  index := R.X
  intSlope := by intro; rfl
  jump := fun i j e => (R.steps i j e).1

def Reciprocal.secondAxis (R : Reciprocal a b P l) : Direction R where
  d := R.u
  unit := R.hu
  select := fun _ y => y
  slope := form_y R.hu
  index := R.Y
  intSlope := by intro; rfl
  jump := fun i j e => (R.steps i j e).2

def Atlas.AllLines (A : Atlas D) : Prop :=
  ∀ x, A.inside x → ∀ v : ℂ, ‖v‖ = 1 → Nonempty (A.Line x v)

structure Flow (A : Atlas D) (v : ℂ) where
  unit : ‖v‖ = 1
  lines : ∀ x (_ : A.inside x), A.Line x v

namespace Flow
variable {v : ℂ} (f : Flow A v)

def chords : Chords D where
  inside := A.inside
  axis := fun z => dot v (A.dev z)
  transverse := fun z => wedge v (A.dev z)
  charts := by
    intro o ho
    obtain ⟨r, hr, inner, iso, _⟩ := A.chart o ho
    refine ⟨r, hr, inner, ?_⟩
    intro y z hy hz
    rw [← iso y hy z hz, sub_dist f.unit]
  lo := fun x => if h : A.inside x then (f.lines x h).lo else 0
  hi := fun x => if h : A.inside x then (f.lines x h).hi else 0
  move := fun x => if h : A.inside x then (f.lines x h).move else fun _ => x
  origin := by
    intro x h
    simpa [h] using (f.lines x h).origin
  bounds := by
    intro x h
    simpa [h] using (f.lines x h).bounds
  interior := by
    intro x h
    simpa [h] using (f.lines x h).interior
  ends := by
    intro x h
    simpa [h] using (f.lines x h).ends
  straight := by
    intro x h t hl hr
    simp only [dite_eq_left h] at hl hr ⊢
    rw [(f.lines x h).straight t ⟨hl,hr⟩]
    exact dot_move _ f.unit _
  length := by
    intro x h s t hs hs' ht ht'
    simp only [dite_eq_left h] at hs hs' ht ht' ⊢
    exact (f.lines x h).length _ ⟨hs,hs'⟩ _ ⟨ht,ht'⟩

theorem convex {g : D → ℝ} (hg : A.ConvexHeight g) : f.chords.LocallyConvex g := by
  refine ⟨hg.1,fun x hx => ?_⟩
  obtain ⟨r,hr,h⟩ := hg.2 x hx
  exact ⟨r,hr,fun y z hy hz h₁ h₂ => h y z hy hz (frame_midpoint f.unit _ _ _ h₁ h₂)⟩

end Flow

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Flow.convex
