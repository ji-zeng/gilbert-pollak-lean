import MeshBase

/-! The two tangent cones at each triangular corner and the complete fan condition. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

def closedCone (x : G.Index) (d : Fin 3) (z : ℂ) : Prop :=
  Gap.ClosedAngle (G.site x (d+2)) (G.site x d) (G.site x (d+1)) z

def openCone (x : G.Index) (d : Fin 3) (z : ℂ) : Prop :=
  Gap.InAngle (G.site x (d+2)) (G.site x d) (G.site x (d+1)) z

def diskFan (u : G.Point) : Prop :=
  (∀ z : ℂ, ∃ (x : G.Index) (d : Fin 3), G.corner x d = u ∧ G.closedCone x d z) ∧
  (∀ (x y : G.Index) (d e : Fin 3), G.corner x d = u → G.corner y e = u →
    ∀ z, G.openCone x d z → G.openCone y e z → x = y)

end GilbertPollak.Plane.Plans

#print axioms GilbertPollak.Plane.Plans.diskFan
