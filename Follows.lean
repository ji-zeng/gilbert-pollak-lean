import MeshBase
import TraceDef

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

abbrev RootTrace (R : Reciprocal a b P l) (S : Set ℂ) (f : ℕ → List ℂ) :=
  Traces R.u R.p R.X R.Y 0 R.n R.E a b P l S f

def Plans.Follows (G : Plans R S) (f : ℕ → List ℂ) : Prop :=
  ∀ i : Fin (R.n + 1), f i.val = R.p (Network.nextMark R.n i.val)::(G i).C.first::(G i).C.inner

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.Follows
