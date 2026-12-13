import Embedding
import Axes

/-! Local planar data used to fill a gap by successive triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
namespace Gap
open Metric Set
open scoped Topology

def area (a b x : ℂ) : ℝ := wedge (b-a) (x-a)
def InAngle (a b c x : ℂ) : Prop := 0 < area a b x ∧ 0 < area b c x
def Clear (S : Set ℂ) (a b : ℂ) : Prop :=
  ∀ x ∈ openSegment ℝ a b, ∀ᶠ y in 𝓝 x, y ∈ S → area a b y = 0

def Vacant (S : Set ℂ) (a b c : ℂ) : Prop :=
  ∀ᶠ x in 𝓝 b, x ∈ S → ¬ InAngle a b c x

/-- At a nonterminal local maximum on the tree, the tree is locally
contained in the level line. At a trivalent vertex no such maximum exists. -/
def MaxLaw (S : Set ℂ) (P : Finset ℂ) : Prop :=
  ∀ a b : ℂ, a ≠ b → ∀ x ∈ S, x ∉ P →
    (∀ᶠ y in 𝓝 x, y ∈ S → area a b y ≤ area a b x) →
    ∀ᶠ y in 𝓝 x, y ∈ S → area a b y = area a b x

/-- A nonterminal at which equality persists along a straight piece
has other points of that piece on both sides. -/
def PeakLaw (S : Set ℂ) (P : Finset ℂ) : Prop :=
  ∀ a b : ℂ, a ≠ b → ∀ x ∈ S, x ∉ P →
    (∀ᶠ y in 𝓝 x, y ∈ S → area a b y ≤ area a b x) →
    ∀ᶠ y in 𝓝 x, area a b y = area a b x → y ∈ S

structure Corner (S : Set ℂ) (a b c : ℂ) : Prop where
  turn : 0 < area a b c
  ab : Clear S a b
  bc : Clear S b c
  empty : Vacant S a b c

theorem area_continuous (a b : ℂ) : Continuous (area a b) := by
  unfold area wedge
  exact (continuous_const.mul (Complex.continuous_im.comp
    (continuous_id.sub continuous_const))).sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)))

theorem cycle (a b c : ℂ) : area a b c = area b c a := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

theorem reverse (a b c : ℂ) : area a b c = -area b a c := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

theorem split (a b c x : ℂ) : area a b x + area b c x + area c a x = area a b c := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

end Gap
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Gap.split
