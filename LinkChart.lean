import BoundaryArc
import WallFamily

/-!
The link of a boundary corner is an interval. Parametrize small
circular arcs from the outgoing to the incoming boundary ray. Their
developed images can wind through an angle larger than a full turn.
Only a local orientation condition is used below.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
variable {D : Type} [MetricSpace D] (A : Atlas D)

/-- The radius is measured in the development. The covering condition
only asks for points reachable with that much intrinsic length. -/
structure LinkChart (x : D) (F G : Set D) (R : ℝ) where
  r : ℝ
  pos : 0 < r
  lt : r < R
  f : ℝ → D
  cont : ContinuousOn f (Icc 0 1)
  simple : InjOn f (Ioo 0 1)
  first : f 0 ∈ F
  last : f 1 ∈ G
  inside : ∀ t ∈ Ioo (0 : ℝ) 1, A.inside (f t)
  small : ∀ t ∈ Ioo (0 : ℝ) 1, dist (f t) x ≤ r
  radius : ∀ t ∈ Ioo (0 : ℝ) 1, dist (A.dev (f t)) (A.dev x) = r
  covers : ∀ y, A.inside y → dist y x ≤ r → dist (A.dev y) (A.dev x) = r →
    ∃ t ∈ Ioo (0 : ℝ) 1, f t = y
  orientation : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > 0, ∀ u ∈ Ioo (0 : ℝ) 1, dist u t < d →
    (t < u → A.LeftAt x (f t) (f u)) ∧ (u < t → A.LeftAt (f t) x (f u))

def Corner (x : D) (F G : Set D) : Prop :=
  ∀ R > 0, Nonempty (A.LinkChart x F G R)

variable {A} {S F G : Set D} {p q : D}

theorem left_flip (A : Atlas D) (p q w : D) :
    A.LeftAt q p w ↔ wedge (A.dev q - A.dev p) (A.dev w - A.dev p) < 0 := by
  have he : wedge (A.dev p - A.dev q) (A.dev w - A.dev q) =
      - wedge (A.dev q - A.dev p) (A.dev w - A.dev p) := by
    simp only [wedge,Complex.sub_re,Complex.sub_im]
    ring
  unfold LeftAt
  rw [he,neg_pos]

/-- At one endpoint, the developed radial coordinate on the chord is
strictly increasing, even if other sheets overlap it. -/
theorem ray_wall (wall : A.Wall S p q) :
    ∃ d > 0, ∀ r : ℝ, 0 < r → r < d →
      ∃ y ∈ S, dist y p ≤ r ∧ dist (A.dev y) (A.dev p) = r ∧
        (∀ z ∈ S, dist (A.dev z) (A.dev p) = r → z = y) ∧
        (∀ w, (A.LeftAt p y w → A.LeftAt p q w) ∧ (A.LeftAt y p w → A.LeftAt q p w)) := by
  obtain ⟨x,v,hv,L,rfl,rfl,rfl⟩ := wall
  have h := L.bounds.1.trans L.bounds.2
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl,h.le⟩
  have hu : L.hi ∈ Icc L.lo L.hi := ⟨h.le,le_rfl⟩
  have radial (u : ℝ) (hu : u ∈ Icc L.lo L.hi) :
      dist (A.dev (L.move u)) (A.dev (L.move L.lo)) = u - L.lo := by
    rw [L.straight _ hu,L.straight _ hl,dist_eq_norm,add_sub_add_left_eq_sub,
      ← sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  refine ⟨L.hi - L.lo,sub_pos.mpr h,?_⟩
  intro r hr hr'
  have ht : L.lo + r ∈ Ioo L.lo L.hi := ⟨by linarith, by linarith⟩
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨L.move (L.lo+r), ⟨_,ht,rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [add_sub_cancel_left,abs_of_pos hr] using L.length _ ht' _ hl
  · rw [radial _ ht',add_sub_cancel_left]
  · rintro _ ⟨t,htt,rfl⟩ he
    rw [radial _ (Ioo_subset_Icc_self htt)] at he
    exact congrArg L.move (by linarith)
  · intro w
    rw [A.left_flip (L.move L.lo) (L.move (L.lo+r)),
        A.left_flip (L.move L.lo) (L.move L.hi)]
    unfold LeftAt
    rw [L.straight _ ht',L.straight _ hu,L.straight _ hl,add_sub_add_left_eq_sub,
        add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,add_sub_cancel_left]
    have ew (u : ℝ) (z : ℂ) : wedge (u • v) z = u * wedge v z := by
      simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
    simp only [ew,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left (sub_pos.mpr h),
      imp_self,true_and]
    intro hn
    apply mul_neg_of_pos_of_neg (sub_pos.mpr h)
    exact lt_of_not_ge (fun hw => hn.not_ge (mul_nonneg hr.le hw))

end GilbertPollak.Plane.Atlas
#print axioms GilbertPollak.Plane.Atlas.ray_wall
