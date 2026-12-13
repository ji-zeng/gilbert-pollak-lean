module

public import GPProof.Lines

/-!
# Developing the boundary and constructing the envelope
-/

@[expose] public section

/-! ## Assembly -/
section
/-!
The common endpoint of the analytic and combinatorial arguments.
The construction of a physical disk and its subdivision is an explicit
hypothesis here. Nothing in this file postulates that construction.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

/-- The two directions are allowed to use separate choices of interior
points, paths, and line coordinates. Both use the same dual graph. -/
def HasPhysicalData (P : Finset ℂ) {A : Finset ℂ} (R : Reciprocal a b A l) : Prop :=
  ∃ (V M I D : Type) (_ : MetricSpace D)
    (J : Dissection P R.u R.p R.n R.X R.Y V M I)
    (F : PhysicalLines D R.E R.X) (H : PhysicalLines D R.E R.Y),
    Nonempty (PhysicalPaths F J.G.adjacent J.G.exterior J.x) ∧
    Nonempty (PhysicalPaths H J.G.adjacent J.G.exterior J.y)

/-- The physical geometry task for indecomposable minimizers with four
or more terminals. The reciprocal triangle layout is already supplied. -/
def DiskConstruction : Prop :=
  ∀ (T : Finset ℂ) (a b : ℂ), Indecomposable T → a ∈ T → 3 < T.card →
    ∀ R : Reciprocal a b (T.erase a) (steiner T), HasPhysicalData T R

theorem of_physical_data {A : Finset ℂ} (R : Reciprocal a b A l)
    (data : HasPhysicalData P R) : rho * mst P ≤ l := by
  obtain ⟨V,M,I,D,inst,J,F,H,⟨paths⟩,⟨paths'⟩⟩ := data
  exact (J.bound R.hu R.disk R.distinct paths.sweep paths'.sweep).trans_eq R.work

theorem gilbert_pollak_of_disk (build : DiskConstruction) : Conjecture := by
  refine full_reduction ?_
  intro T x y prime hx _ t
  by_cases small : T.card ≤ 3
  · exact steiner_ratio_card_le_three T small
  obtain ⟨R⟩ := t.reciprocal
  exact of_physical_data R (build T x y prime hx (by omega) R)

/-- An unconditional consequence. Any counterexample would require
an indecomposable Euclidean minimizing tree for which the physical
construction fails. The cardinality and tree claims are part of the proof. -/
theorem obstruction (bad : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ), Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧
      Full a b (T.erase a) (steiner T) ∧
      steiner T < rho * mst T ∧
      (∀ R : Reciprocal a b (T.erase a) (steiner T), ¬ HasPhysicalData T R) := by
  by_contra hn
  apply bad
  refine full_reduction ?_
  intro T x y prime hx _ t
  by_cases small : T.card ≤ 3
  · exact steiner_ratio_card_le_three T small
  by_contra! h
  exact hn ⟨T,x,y,prime,hx,by omega,t,h,fun R d => (not_le.mpr h) (of_physical_data R d)⟩

end GilbertPollak.Plane
end
end

/-! ## Atlas -/
section
/-!
Intrinsic hypotheses on a physical disk. The development is allowed
to overlap itself. In the interior it maps small metric balls isometrically
onto genuine open Euclidean balls. We separately formulate the boundary
sector condition used to control continuity of the envelope.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Metric Set
variable {D : Type*} [MetricSpace D]

structure Atlas (D : Type*) [MetricSpace D] where
  inside : D → Prop
  dev : D → ℂ
  continuous : Continuous dev
  chart : ∀ o, inside o → ∃ r > 0,
    (∀ y ∈ ball o r, inside y) ∧
    (∀ y ∈ ball o r, ∀ z ∈ ball o r, dist (dev y) (dev z) = dist y z) ∧
    ∀ w ∈ ball (dev o) r, ∃ y ∈ ball o r, dev y = w

namespace Atlas
variable (A : Atlas D)

structure Line (x : D) (v : ℂ) where
  lo : ℝ
  hi : ℝ
  move : ℝ → D
  origin : move 0 = x
  bounds : lo < 0 ∧ 0 < hi
  interior : ∀ t, lo < t → t < hi → A.inside (move t)
  ends : ¬ A.inside (move lo) ∧ ¬ A.inside (move hi)
  straight : ∀ t ∈ Icc lo hi, A.dev (move t) = A.dev x + t • v
  length : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, dist (move s) (move t) ≤ |s-t|

def ConvexHeight (u : D → ℝ) : Prop :=
  Continuous u ∧ ∀ x, A.inside x → ∃ d > 0, ∀ y z,
    dist y x < d → dist z x < d →
    A.dev y + A.dev z = 2 * A.dev x → 2 * u x ≤ u y + u z

def Radial : Prop :=
  ∀ x, ¬ A.inside x → ∃ r > 0, ∀ y, A.inside y → dist y x < r →
    ∃ (f : ℝ → D) (v : ℂ), f 0 = x ∧ f (dist y x) = y ∧
      ContinuousOn f (Icc 0 r) ∧ (∀ t ∈ Ioo 0 r, A.inside (f t)) ∧
      (∀ t ∈ Icc 0 r, A.dev (f t) = A.dev x + t • v)

def Greatest (g u : D → ℝ) : Prop :=
  A.ConvexHeight u ∧ (∀ x, ¬ A.inside x → u x = g x) ∧
  ∀ f, A.ConvexHeight f → (∀ x, ¬ A.inside x → f x = g x) → ∀ x, f x ≤ u x

theorem interior_open : IsOpen {x | A.inside x} := by
  refine Metric.isOpen_iff.mpr ?_
  intro x hx
  obtain ⟨r, hr, h, _⟩ := A.chart x hx
  exact ⟨r,hr,fun y hy => h y hy⟩

end Atlas
end GilbertPollak.Plane
end
end

/-! ## Axes -/
section
/-! The two test directions and the affine coordinates of physical slopes. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

def wedge (v z : ℂ) : ℝ := v.re*z.im - v.im*z.re

/-- Linear part of the affine piece with dual potential in lattice
coordinates (x,y). Heights have been divided by the inradius rho. -/
def form (u : ℂ) (x y : ℝ) (z : ℂ) : ℝ := -wedge (vec u x y) z / rho

theorem norm_id {v : ℂ} (h : ‖v‖ = 1) : v.re*v.re + v.im*v.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, h, one_pow]

theorem rho_sq : rho^2 = 3/4 := by
  unfold rho
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem wedge_vec {u : ℂ} (hu : ‖u‖ = 1) (x y a b : ℝ) :
    wedge (vec u x y) (vec u a b) = rho * (x * b - y * a) := by
  simp only [wedge, vec, Complex.mul_re, Complex.mul_im]
  linear_combination rho * (x * b - y * a) * norm_id hu

theorem form_split {v u : ℂ} (hv : ‖v‖ = 1) (x y : ℝ) (z : ℂ) :
    form u x y z = form u x y v * dot v z + form u x y (Complex.I * v) * wedge v z := by
  unfold form
  simp only [wedge,dot,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  have h := rho_pos.ne'
  field_simp
  linear_combination ((vec u x y).re*z.im - (vec u x y).im*z.re) * norm_id hv

theorem form_x {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    form u x y (vec u 0 (-1)) = x := by
  rw [form,wedge_vec hu]
  have h := rho_pos.ne'
  field_simp
  ring

theorem form_y {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    form u x y u = y := by
  have he : vec u 1 0 = u := by
    have e : (⟨1 - 0/2, rho*0⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
    rw [vec,e,mul_one]
  nth_rw 2 [← he]
  rw [form,wedge_vec hu]
  have h := rho_pos.ne'
  field_simp
  ring

theorem sub_dist {v : ℂ} (hv : ‖v‖ = 1) (p q : ℂ) :
    dist p q ^ 2 = (dot v p - dot v q)^2 + (wedge v p - wedge v q)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,dot,wedge]
  linear_combination - ((p.re-q.re)^2 + (p.im-q.im)^2) * norm_id hv

theorem form_add (u : ℂ) (x y : ℝ) (z w : ℂ) :
    form u x y (z+w) = form u x y z + form u x y w := by
  simp only [form,wedge,Complex.add_re,Complex.add_im]
  ring

theorem dot_move (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) (t : ℝ) :
    dot v (z + t • v) = dot v z + t ∧ wedge v (z + t • v) = wedge v z := by
  simp only [dot, wedge, Complex.add_re,Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor
  · linear_combination t * norm_id hv
  · ring

theorem frame_midpoint {v : ℂ} (hv : ‖v‖ = 1) (x y z : ℂ)
    (h : dot v y + dot v z = 2 * dot v x)
    (k : wedge v y + wedge v z = 2 * wedge v x) : y+z = 2*x := by
  have he := norm_id hv
  unfold wedge at k
  unfold dot at h
  rw [two_mul]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im]
  · linear_combination v.re * h - v.im * k - (y.re+z.re-2*x.re)*he
  · linear_combination v.im * h + v.re * k - (y.im+z.im-2*x.im)*he

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ}

theorem Layout.edge_unit {u : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
    {i j : ℕ} {E : Edges} (T : Layout u p X Y i j E a b P l) :
    ∀ k m, E k m → ‖vec u (X k) (Y k) - vec u (X m) (Y m)‖ = 1 := by
  induction T with
  | tip h _ he =>
    rintro k m ⟨rfl,rfl⟩
    rw [he,ray_norm h]
  | fork h he _ _ _ _ _ ih ir =>
    intro k m e
    rcases e with e|e|⟨rfl,rfl⟩
    · exact ih k m e
    · exact ir k m e
    · rw [he,ray_norm h]

theorem Reciprocal.steps (R : Reciprocal a b P l) (i j : ℕ) (e : R.E i j) :
    |R.X i - R.X j| ≤ 1 ∧ |R.Y i - R.Y j| ≤ 1 := by
  have h := R.layout.edge_unit i j e
  rw [vec_sub] at h
  have he := vec_sq R.hu ((R.X i : ℝ) - R.X j) ((R.Y i : ℝ)-R.Y j)
  rw [h,one_pow] at he
  have H (x y : ℝ) (h : 1 = x^2 + y^2 - x*y) : |x| < 2 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (x-2*y)]
  have hx : |R.X i - R.X j| < 2 := by exact_mod_cast H _ _ he
  have hy : |R.Y i - R.Y j| < 2 := by
    have H' := H ((R.Y i : ℝ)-R.Y j) ((R.X i : ℝ)-R.X j) (by linarith)
    exact_mod_cast H'
  omega

end GilbertPollak.Plane
end
end

/-! ## Direction -/
section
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
end
end

/-! ## Banks -/
section
/-!
Initial height on a capped layout.

The constants of the affine pieces are cumulative moments of the leaf
forces. A subtree moment reduces to the moment on its initial edge.
Consequently two incident pieces agree at the edge, with the larger
piece on its own side near an interior contact.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows Filter
open scoped Classical Topology

variable {u a b c d : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P : Finset ℂ} {l : ℝ}

/-- Sum of moments up to and including leaf j. Slot zero is the root. -/
def bankMoment (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) (j : ℕ) : ℝ :=
  ∑ k ∈ range j, wedge (vec u (X k) (Y k) - vec u (X (k+1)) (Y (k+1))) (p (k+1))

private theorem ray_moment (h : a ≠ b) : wedge (ray a b) b = wedge (ray a b) a := by
  have hn : (↑(dist a b) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  have he : (↑(dist a b) : ℂ) * ray a b = b - a := mul_div_cancel₀ _ hn
  apply sub_eq_zero.mp
  calc
    _ = wedge (ray a b) (b-a) := by
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    _ = 0 := by
      rw [← he]
      simp only [wedge, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

/-- Summing over the head side of the edge a→b leaves a single force
acting on its line. This includes the edge incident to the root. -/
theorem Layout.moment (T : Layout u p X Y i j E a b P l) :
    bankMoment u p X Y j - bankMoment u p X Y i =
      wedge (vec u (X i) (Y i) - vec u (X j) (Y j)) a := by
  induction T with
  | tip h leaf he =>
    unfold bankMoment
    rw [sum_range_succ, add_sub_cancel_left, leaf, he, ray_moment h]
  | @fork i k j E F a b c d P Q l r h he L R hd hb pos hl hr =>
    have add : wedge (vec u (X i) (Y i) - vec u (X k) (Y k)) b +
               wedge (vec u (X k) (Y k) - vec u (X j) (Y j)) b =
               wedge (vec u (X i) (Y i) - vec u (X j) (Y j)) b := by
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    rw [he, ray_moment h] at add
    rw [he]
    linarith only [hl, hr, add]

/-- Every reciprocal edge is the base of a subtree interval. -/
theorem Layout.subtree (T : Layout u p X Y i j E a b P l) :
    ∀ s t, E s t → ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout u p X Y s t F c d Q r := by
  induction T with
  | tip h leaf he =>
    rintro s t ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, _, .tip h leaf he⟩
  | fork h he L R hd hb pos hl hr =>
    intro s t e
    rcases e with e | e | ⟨rfl, rfl⟩
    · exact hl s t e
    · exact hr s t e
    · exact ⟨_, _, _, _, _, .fork h he L R hd hb pos⟩

namespace Reciprocal
variable (R : Reciprocal a b P l)

/-- The first piece has constant term zero. The normalization by rho
is the same as for the linear parts in form. -/
def panel (i : ℕ) (z : ℂ) : ℝ :=
  form R.u (R.X i) (R.Y i) z + (-bankMoment R.u R.p R.X R.Y i / rho)

theorem panel_continuous (i : ℕ) : Continuous (R.panel i) := by
  unfold panel form wedge
  exact (((((continuous_const.mul Complex.continuous_im).sub
    (continuous_const.mul Complex.continuous_re)).neg).div_const rho).add continuous_const)

theorem panel_midpoint (i : ℕ) {x y z : ℂ} (h : y + z = 2*x) :
    2 * R.panel i x = R.panel i y + R.panel i z := by
  rw [two_mul] at h
  have h' := congrArg (form R.u (R.X i) (R.Y i)) h
  rw [form_add, form_add] at h'
  unfold panel
  linarith only [h']

/-- Along the oriented edge c→d, gap i is on the right and j on the left.
This formula fixes both the sign and the constant of the jump. -/
theorem panel_jump {F : Edges} {Q : Finset ℂ} {r : ℝ}
    (T : Layout R.u R.p R.X R.Y i j F c d Q r) (z : ℂ) :
    R.panel j z - R.panel i z = wedge (ray c d) (z-c) / rho := by
  have hm := T.moment
  have h : bankMoment R.u R.p R.X R.Y j =
      wedge (vec R.u (R.X i) (R.Y i) - vec R.u (R.X j) (R.Y j)) c +
      bankMoment R.u R.p R.X R.Y i := sub_eq_iff_eq_add.mp hm
  unfold panel form
  rw [h, ← T.base]
  simp only [wedge, Complex.sub_re, Complex.sub_im]
  ring

end Reciprocal

variable {D : Type*} [MetricSpace D]

/-- Geometric input for the initial height. Distinct gaps in contact meet
on the initial segment of the corresponding subtree. At interior points
of contact its two banks locally occupy the specified half-planes.
No half-plane condition is imposed at a boundary leaf, where the sector
can wrap. All incidence and neighborhood statements are intrinsic. -/
structure Banks (R : Reciprocal a b P l) (A : Atlas D) where
  gap : ℕ → D → Prop
  finite : ∀ i x, gap i x → i ≤ R.n
  closed : ∀ i, IsClosed {x | gap i x}
  cover : ∀ x, ∃ i, gap i x
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → gap i x → gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ A.dev x = c + t • ray c d) ∧
      (A.inside x → ∃ δ > 0, ∀ y, dist y x < δ →
        (gap i y → wedge (ray c d) (A.dev y - c) ≤ 0) ∧
        (gap j y → 0 ≤ wedge (ray c d) (A.dev y - c)))

namespace Banks
variable {R : Reciprocal a b P l} {A : Atlas D} (B : Banks R A)

private theorem agree {x : D} (e : R.E i j) (hi : B.gap i x) (hj : B.gap j x) :
    R.panel i (A.dev x) = R.panel j (A.dev x) := by
  obtain ⟨c, d, F, Q, r, T, ⟨t, _, _, ht⟩, _⟩ := B.contact i j x e hi hj
  symm
  apply sub_eq_zero.mp
  rw [R.panel_jump T, ht, add_sub_cancel_left]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Read any incident piece. The value is independent of the choice. -/
def old (x : D) : ℝ := R.panel (Classical.choose (B.cover x)) (A.dev x)

theorem old_eq (i : ℕ) (x : D) (hi : B.gap i x) : B.old x = R.panel i (A.dev x) := by
  let j := Classical.choose (B.cover x)
  have hj : B.gap j x := Classical.choose_spec (B.cover x)
  change R.panel j (A.dev x) = R.panel i (A.dev x)
  rcases B.meet j i x hj hi with h | h | h
  · rw [h]
  · exact B.agree h hj hi
  · exact (B.agree h hi hj).symm

theorem old_affine : ∀ i, ∃ b : ℝ, ∀ x, B.gap i x →
    B.old x = form R.u (R.X i) (R.Y i) (A.dev x) + b :=
  fun i => ⟨-bankMoment R.u R.p R.X R.Y i / rho, B.old_eq i⟩

/-- For a finite closed cover, a local assertion on every incident gap
holds in a neighborhood. The other gaps can be avoided simultaneously. -/
private theorem nearby (x : D) {q : D → Prop}
    (h : ∀ i, B.gap i x → ∀ᶠ y in 𝓝 x, B.gap i y → q y) : ∀ᶠ y in 𝓝 x, q y := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ range (R.n + 1), B.gap i y → q y := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : B.gap i x
    · exact h i hi
    · have hnot : ∀ᶠ y in 𝓝 x, ¬ B.gap i y :=
        (B.closed i).isOpen_compl.mem_nhds hi
      exact hnot.mono fun y hy hg => (hy hg).elim
  refine hall.mono ?_
  intro y hy
  obtain ⟨i, hi⟩ := B.cover y
  exact hy i (mem_range.mpr (Nat.lt_succ_of_le (B.finite i y hi))) hi

theorem old_continuous : Continuous B.old := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rw [← Metric.eventually_nhds_iff]
  apply B.nearby
  intro i hi
  have hc : ContinuousAt (fun y => R.panel i (A.dev y)) x :=
    ((R.panel_continuous i).comp A.continuous).continuousAt
  have he : ∀ᶠ y in 𝓝 x, dist (R.panel i (A.dev y)) (R.panel i (A.dev x)) < ε :=
    Metric.eventually_nhds_iff.mpr (Metric.continuousAt_iff.mp hc ε hε)
  refine he.mono ?_
  intro y hy hg
  rw [B.old_eq i x hi, B.old_eq i y hg]
  exact hy

/-- Every incident affine piece supports the height locally at an
interior point. At a junction the argument compares gaps pairwise. -/
theorem old_support (i : ℕ) (x : D) (hx : A.inside x) (hi : B.gap i x) :
    ∀ᶠ y in 𝓝 x, R.panel i (A.dev y) ≤ B.old y := by
  apply B.nearby
  intro j hj
  rcases B.meet i j x hi hj with h | h | h
  · subst j
    exact Eventually.of_forall fun y hy => (B.old_eq i y hy).symm.le
  · obtain ⟨c, d, F, Q, r, T, _, hs⟩ := B.contact i j x h hi hj
    obtain ⟨δ, hδ, ht⟩ := hs hx
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro y hy hg
    rw [B.old_eq j y hg, ← sub_nonneg, R.panel_jump T]
    exact div_nonneg ((ht y hy).2 hg) rho_pos.le
  · obtain ⟨c, d, F, Q, r, T, _, hs⟩ := B.contact j i x h hj hi
    obtain ⟨δ, hδ, ht⟩ := hs hx
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro y hy hg
    rw [B.old_eq j y hg, ← sub_nonpos, R.panel_jump T]
    exact div_nonpos_of_nonpos_of_nonneg ((ht y hy).1 hg) rho_pos.le

theorem old_convex : A.ConvexHeight B.old := by
  refine ⟨B.old_continuous, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := B.cover x
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp (B.old_support i x hx hi)
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hm
  rw [B.old_eq i x hi, R.panel_midpoint i hm]
  exact add_le_add (hs hy) (hs hz)

end Banks
end GilbertPollak.Plane
end
end

/-! ## Normal -/
section
/-!
The signed jump across a straight side. Heights use the affine forms
in Axes, so the potential jump is tangent to the side after rotating
the gradient back to the force coordinates.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane

private theorem scale_form (u : ℂ) (x y : ℝ) (z : ℂ) :
    rho * form u x y z = -wedge (vec u x y) z := by
  rw [form, mul_div_cancel₀ _ rho_pos.ne']

/-- Subtract the common value at p to eliminate both affine constants. -/
private theorem relative_height {u p : ℂ} {x y a b c d : ℝ}
    (eqp : form u x y p + c = form u a b p + d) (z : ℂ) :
    wedge (vec u x y - vec u a b) (z-p) =
      rho * (form u a b z + d - (form u x y z + c)) := by
  calc
    _ = rho * ((form u a b z + d - (form u x y z + c)) -
        (form u a b p + d - (form u x y p + c))) := by
      simp only [mul_sub, mul_add, scale_form]
      simp only [wedge, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by rw [eqp, sub_self, sub_zero]

/-- Determine the coefficient of a vector parallel to t using a single
transverse test vector z. No division by a coordinate of t is needed. -/
private theorem parallel_factor {v t z : ℂ} (h : wedge v t = 0)
    (hz : 0 < wedge t z) :
    v = (↑(wedge v z / wedge t z) : ℂ) * t := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hz.ne']
    unfold wedge at h ⊢
    linear_combination -z.re * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hz.ne']
    unfold wedge at h ⊢
    linear_combination -z.im * h

/-- Endpoint agreement makes the potential difference parallel to the
edge. A test point strictly to its left fixes the sign of the coefficient. -/
theorem normal_jump {u p q : ℂ} {x y a b c d : ℝ}
    (eqp : form u x y p + c = form u a b p + d)
    (eqq : form u x y q + c = form u a b q + d)
    (left : ∃ w, 0 < wedge (q-p) (w-p) ∧ form u a b w + d ≤ form u x y w + c) :
    ∃ k : ℝ, 0 ≤ k ∧ vec u x y - vec u a b = (k : ℂ) * (p-q) := by
  obtain ⟨w, hw, hle⟩ := left
  have hq : wedge (vec u x y - vec u a b) (q-p) = 0 := by
    rw [relative_height eqp, eqq, sub_self, mul_zero]
  have ht : wedge (vec u x y - vec u a b) (w-p) ≤ 0 := by
    rw [relative_height eqp]
    exact mul_nonpos_of_nonneg_of_nonpos rho_pos.le (sub_nonpos.mpr hle)
  refine ⟨-(wedge (vec u x y - vec u a b) (w-p) / wedge (q-p) (w-p)),
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht hw.le), ?_⟩
  rw [← neg_sub q p, Complex.ofReal_neg, neg_mul_neg]
  exact parallel_factor hq hw

/-- For an interior edge choose two opposite points in a sufficiently
small chart. Local midpoint convexity gives the test on the left side. -/
theorem interior_test {D : Type*} [MetricSpace D] {A : Atlas D} {g : D → ℝ}
    (hg : A.ConvexHeight g) {u p q : ℂ} {x y a b c d : ℝ}
    (o : D) (ho : A.inside o) (he : g o = form u a b (A.dev o) + d)
    (around : ∀ r : ℝ, 0 < r → ∃ l k : D,
      dist l o < r ∧ dist k o < r ∧ A.dev l + A.dev k = 2 * A.dev o ∧
      0 < wedge (q-p) (A.dev l-p) ∧ g l = form u x y (A.dev l) + c ∧
      g k = form u a b (A.dev k) + d) :
    ∃ w, 0 < wedge (q-p) (w-p) ∧ form u a b w + d ≤ form u x y w + c := by
  obtain ⟨r, hr, hmid⟩ := hg.2 o ho
  obtain ⟨l, k, hl, hk, hs, hw, hgl, hgk⟩ := around r hr
  refine ⟨A.dev l, hw, ?_⟩
  have hm := hmid l k hl hk hs
  rw [he, hgl, hgk] at hm
  have hf : form u a b (A.dev l) + form u a b (A.dev k) =
      2 * form u a b (A.dev o) := by
    rw [← form_add, hs, two_mul, form_add, two_mul]
  linarith only [hm, hf]

end GilbertPollak.Plane
end

/-! ## MaxLine -/
section
/-!
Straight lifts in a compact flat development. A ray can be continued
while its endpoint is interior. Shorter lifts agree, even when the
development overlaps itself. Compactness bounds the continuation times
and supplies the endpoint of the limiting lift.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas

variable {D : Type*} [MetricSpace D] (A : Atlas D)
    {x : D} {v : ℂ} {b c : ℝ} {f g : ℝ → D}

private theorem speed (hv : ‖v‖ = 1) (w : ℂ) (s t : ℝ) :
    dist (w + s • v) (w + t • v) = |s-t| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hv, mul_one]

private theorem speed_zero (hv : ‖v‖ = 1) (w : ℂ) (s : ℝ) :
    dist (w + s • v) w = |s| := by
  simpa using speed hv w s 0

/-- A ray may touch the boundary only at its terminal time. -/
private structure Ray (x : D) (v : ℂ) (b : ℝ) (f : ℝ → D) : Prop where
  nonneg : 0 ≤ b
  start : f 0 = x
  stay : ∀ t, 0 ≤ t → t < b → A.inside (f t)
  proj : ∀ t, 0 ≤ t → t ≤ b → A.dev (f t) = A.dev x + t • v
  length : ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → dist (f s) (f t) ≤ t-s

private theorem close_on_ray (hf : A.Ray x v b f) {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ b) (ht : 0 ≤ t) (ht' : t ≤ b) :
    dist (f s) (f t) ≤ |s-t| := by
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.length _ _ hs h ht'
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.length _ _ ht h hs'

/-- Two lifts agree up to the earlier boundary hit. Use intrinsic
neighborhoods to prevent switching between coincident projections. -/
private theorem consistent (hf : A.Ray x v b f) (hg : A.Ray x v c g)
    {t : ℝ} (ht : 0 ≤ t) (hb : t < b) (hc : t < c) : f t = g t := by
  have hp : IsPreconnected (Set.Icc (0 : ℝ) t) := isPreconnected_Icc
  have H : (f 0 = g 0) ↔ (f t = g t) := by
    refine hp.induction₂ (fun u v => f u = g u ↔ f v = g v) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    intro u hu
    have h₁ := hu.2.trans_lt hb
    have h₂ := hu.2.trans_lt hc
    apply Metric.mem_nhdsWithin_iff.mpr
    by_cases h : f u = g u
    · obtain ⟨r, hr, _, hball, _⟩ := A.chart _ (hf.stay _ hu.1 h₁)
      refine ⟨r, hr, ?_⟩
      intro v hv
      have hvu : |v-u| < r := by rw [← Real.dist_eq]; exact hv.1
      have hf' := hv.2.2.trans hb.le
      have hg' := hv.2.2.trans hc.le
      have ha := (A.close_on_ray hf hv.2.1 hf' hu.1 h₁.le).trans_lt hvu
      have hb' := (A.close_on_ray hg hv.2.1 hg' hu.1 h₂.le).trans_lt hvu
      rw [← h] at hb'
      have hs := hball _ ha _ hb'
      rw [hf.proj _ hv.2.1 hf', hg.proj _ hv.2.1 hg', dist_self] at hs
      have he : f v = g v := dist_eq_zero.mp hs.symm
      exact ⟨fun _ => he, fun _ => h⟩
    · have hpos := dist_pos.mpr h
      refine ⟨dist (f u) (g u) / 2, by linarith, ?_⟩
      intro v hv
      have hvu : |v-u| < dist (f u) (g u) / 2 := by rw [← Real.dist_eq]; exact hv.1
      have ha := (A.close_on_ray hf hv.2.1 (hv.2.2.trans hb.le) hu.1 h₁.le).trans_lt hvu
      have hb' := (A.close_on_ray hg hv.2.1 (hv.2.2.trans hc.le) hu.1 h₂.le).trans_lt hvu
      refine ⟨fun h₀ => False.elim (h h₀), ?_⟩
      intro he
      rw [dist_comm, he] at ha
      exfalso
      linarith [dist_triangle (f u) (g v) (g u)]
  exact H.mp (hf.start.trans hg.start.symm)


private theorem stationary (x : D) (v : ℂ) : A.Ray x v 0 (fun _ => x) where
  nonneg := le_rfl
  start := rfl
  stay := by intro t ht ht'; linarith
  proj := by intro t ht ht'; simp [ht'.antisymm ht]
  length := by intro s t _ h _; simp [h]

/-- At every interior endpoint one can prolong the lifted ray inside a
single isometric chart. -/
private theorem extend (hv : ‖v‖ = 1) (hf : A.Ray x v b f) (he : A.inside (f b)) :
    ∃ b' > b, ∃ f', A.Ray x v b' f' := by
  obtain ⟨r, hr, inside, chart, shift⟩ := A.chart _ he
  let c := b + r/2
  have hbc : b < c := by dsimp [c]; linarith
  have lift (t : ℝ) : ∃ y, b < t → t ≤ c → dist y (f b) < r ∧
      A.dev y = A.dev (f b) + (t-b) • v := by
    by_cases h : b < t ∧ t ≤ c
    · have h₀ : dist (A.dev (f b) + (t-b) • v) (A.dev (f b)) < r := by
        dsimp [c] at h
        rw [speed_zero hv, abs_of_pos (sub_pos.mpr h.1)]
        linarith
      obtain ⟨y, hy⟩ := shift _ h₀
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨x, fun h₁ h₂ => False.elim (h ⟨h₁, h₂⟩)⟩
  let g (t : ℝ) := if t ≤ b then f t else (lift t).choose
  have old (t : ℝ) (ht : t ≤ b) : g t = f t := by simp [g, ht]
  have new (t : ℝ) (ht : b ≤ t) (ht' : t ≤ c) :
      dist (g t) (f b) < r ∧ A.dev (g t) = A.dev (f b) + (t-b) • v := by
    rcases eq_or_lt_of_le ht with rfl | h
    · simp [old _ le_rfl, hr]
    · simpa only [g, h.not_ge, ↓reduceIte] using (lift t).choose_spec h ht'
  have len (s t : ℝ) (hs : b ≤ s) (hst : s ≤ t) (ht : t ≤ c) :
      dist (g s) (g t) ≤ t-s := by
    obtain ⟨h₁, h₂⟩ := new s hs (hst.trans ht)
    obtain ⟨h₃, h₄⟩ := new t (hs.trans hst) ht
    rw [← chart _ h₁ _ h₃, h₂, h₄, speed hv, abs_le]
    constructor <;> linarith
  refine ⟨c, hbc, g, hf.nonneg.trans hbc.le, (old 0 hf.nonneg).trans hf.start, ?_, ?_, ?_⟩
  · intro t h₁ h₂
    rcases lt_or_ge t b with h | h
    · rw [old t h.le]; exact hf.stay t h₁ h
    · exact inside _ (new _ h h₂.le).1
  · intro t h₁ h₂
    rcases le_total t b with h | h
    · rw [old t h]; exact hf.proj t h₁ h
    · rw [(new _ h h₂).2, hf.proj _ hf.nonneg le_rfl, add_assoc,
        ← add_smul, show b + (t-b) = t by ring]
  · intro s t hs hst ht
    rcases le_total t b with h | h
    · rw [old _ (hst.trans h), old _ h]; exact hf.length s t hs hst h
    rcases le_total b s with h' | h'
    · exact len s t h' hst ht
    · have h₁ : dist (g s) (g b) ≤ b-s := by
        rw [old _ h', old _ le_rfl]
        exact hf.length s b hs h' le_rfl
      linarith [len b t le_rfl h ht, dist_triangle (g s) (g b) (g t)]

variable [CompactSpace D]

/-- Intrinsic nested closed balls supply the endpoint of a unit-speed
lift defined on a half-open interval. -/
private theorem endpoint (p : ℝ → D) (hb : 0 < b)
    (hlen : ∀ u v, 0 ≤ u → u ≤ v → v < b → dist (p u) (p v) ≤ v-u) :
    ∃ z, ∀ t, 0 ≤ t → t < b → dist z (p t) ≤ b-t := by
  let T := {t : ℝ // 0 ≤ t ∧ t < b}
  let _ : Nonempty T := ⟨⟨0, le_rfl, hb⟩⟩
  let B (i : T) := Metric.closedBall (p i.val) (b-i.val)
  have incl (i j : T) (h : i.val ≤ j.val) : B j ⊆ B i := by
    intro z hz
    change dist z (p j.val) ≤ b-j.val at hz
    change dist z (p i.val) ≤ b-i.val
    have H := hlen _ _ i.property.1 h j.property.2
    rw [dist_comm] at H
    linarith [dist_triangle z (p j.val) (p i.val)]
  have dir : Directed (· ⊇ ·) B := by
    intro i j
    rcases le_total i.val j.val with h | h
    · exact ⟨j, incl i j h, Set.Subset.rfl⟩
    · exact ⟨i, Set.Subset.rfl, incl j i h⟩
  have ne (i : T) : (B i).Nonempty :=
    ⟨p i.val, Metric.mem_closedBall_self (sub_nonneg.mpr i.property.2.le)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    B dir ne (fun _ => Metric.isClosed_closedBall.isCompact) (fun _ => Metric.isClosed_closedBall)
  exact ⟨z, fun t ht ht' => Set.mem_iInter.mp hz (⟨t, ht, ht'⟩ : T)⟩

/-- Complete the lift at its limiting time using the intrinsic metric.
Continuity identifies the developed image of that endpoint. -/
private theorem close_ray (hv : ‖v‖ = 1) (hb : 0 < b) (p : ℝ → D) (hp : p 0 = x)
    (hs : ∀ t, 0 ≤ t → t < b → A.inside (p t))
    (hπ : ∀ t, 0 ≤ t → t < b → A.dev (p t) = A.dev x + t • v)
    (hlen : ∀ u w, 0 ≤ u → u ≤ w → w < b → dist (p u) (p w) ≤ w-u) :
    ∃ f, A.Ray x v b f := by
  obtain ⟨z, hz⟩ := endpoint p hb hlen
  have hdev : A.dev z = A.dev x + b • v := by
    by_contra hn
    let δ := dist (A.dev z) (A.dev x + b • v)
    have hδ : 0 < δ := dist_pos.mpr hn
    obtain ⟨ε, hε, hnear⟩ := Metric.continuous_iff.mp A.continuous z (δ/2) (by linarith)
    let e := min (b/2) (min (ε/2) (δ/4))
    have he : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have h₁ : e ≤ b/2 := min_le_left _ _
    have h₂ : e ≤ ε/2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h₃ : e ≤ δ/4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hl : 0 ≤ b-e := by linarith
    have hr : b-e < b := by linarith
    have h := hnear (p (b-e)) (by rw [dist_comm]; linarith [hz _ hl hr])
    have ht : δ ≤ dist (A.dev z) (A.dev (p (b-e))) +
        dist (A.dev (p (b-e))) (A.dev x + b • v) := dist_triangle _ _ _
    rw [dist_comm] at h
    rw [hπ _ hl hr] at h ht
    rw [speed hv, show b-e-b = -e by ring, abs_neg, abs_of_pos he] at ht
    linarith
  let f (t : ℝ) := if t = b then z else p t
  have h₀ (t : ℝ) (ht : t < b) : f t = p t := by simp [f, ht.ne]
  have h₁ : f b = z := by simp [f]
  refine ⟨f, hb.le, (h₀ _ hb).trans hp, ?_, ?_, ?_⟩
  · intro t h h'
    rw [h₀ t h']
    exact hs t h h'
  · intro t h h'
    rcases lt_or_eq_of_le h' with ht | rfl
    · rw [h₀ t ht]; exact hπ t h ht
    · rw [h₁]; exact hdev
  · intro u w hu huw hw
    rcases lt_or_eq_of_le huw with huw | rfl
    · rw [h₀ u (huw.trans_le hw)]
      rcases lt_or_eq_of_le hw with hw | rfl
      · rw [h₀ w hw]; exact hlen _ _ hu huw.le hw
      · rw [h₁, dist_comm]; exact hz _ hu huw
    · simp

/-- Take the supremum of possible continuation times. The development
bounds them, and agreement of all shorter lifts gives the limiting ray. -/
private theorem maximal (hx : A.inside x) (hv : ‖v‖ = 1) :
    ∃ b > 0, ∃ f, A.Ray x v b f ∧ ¬ A.inside (f b) := by
  let S := {t : ℝ | ∃ f, A.Ray x v t f}
  have hc : Continuous (fun z => dist (A.dev z) (A.dev x)) :=
    A.continuous.dist continuous_const
  obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ _⟩ hc.continuousOn
  have bd : BddAbove S := by
    refine ⟨dist (A.dev z) (A.dev x), ?_⟩
    rintro t ⟨f, hf⟩
    have hu : dist (A.dev (f t)) (A.dev x) ≤ dist (A.dev z) (A.dev x) := hmax (Set.mem_univ _)
    rwa [hf.proj _ hf.nonneg le_rfl, speed_zero hv, abs_of_nonneg hf.nonneg] at hu
  obtain ⟨a, ha, f, hf⟩ := A.extend hv (A.stationary x v) hx
  have haS : a ∈ S := ⟨f, hf⟩
  let b := sSup S
  have hb : 0 < b := ha.trans_le (le_csSup bd haS)
  have pick (t : ℝ) : ∃ p, t < b → ∃ c > t, A.Ray x v c p := by
    by_cases h : t < b
    · obtain ⟨c, ⟨p, hp⟩, hc⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨a, haS⟩) h
      exact ⟨p, fun _ => ⟨c, hc, hp⟩⟩
    · exact ⟨f, fun h' => False.elim (h h')⟩
  let p (t : ℝ) := (pick t).choose t
  have hp : p 0 = x := by
    obtain ⟨_, _, h⟩ := (pick 0).choose_spec hb
    exact h.start
  have hs (t : ℝ) (ht : 0 ≤ t) (ht' : t < b) : A.inside (p t) := by
    obtain ⟨_, hc, h⟩ := (pick t).choose_spec ht'
    exact h.stay t ht hc
  have hπ (t : ℝ) (ht : 0 ≤ t) (ht' : t < b) : A.dev (p t) = A.dev x + t • v := by
    obtain ⟨_, hc, h⟩ := (pick t).choose_spec ht'
    exact h.proj t ht hc.le
  have hlen (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w < b) :
      dist (p u) (p w) ≤ w-u := by
    obtain ⟨_, hc, h⟩ := (pick u).choose_spec (huw.trans_lt hw)
    obtain ⟨_, hc', h'⟩ := (pick w).choose_spec hw
    have he : p u = (pick w).choose u := A.consistent h h' hu hc (huw.trans_lt hc')
    rw [he]
    exact h'.length u w hu huw hc'.le
  obtain ⟨g, hg⟩ := A.close_ray hv hb p hp hs hπ hlen
  refine ⟨b, hb, g, hg, ?_⟩
  intro hi
  obtain ⟨b', h', k, hk⟩ := A.extend hv hg hi
  exact h'.not_ge (le_csSup bd (show b' ∈ S from ⟨k, hk⟩))

/-- Each unit vector through an interior point gives a maximal lifted
straight segment ending at the boundary on both sides. -/
theorem line_exists (A : Atlas D) (x : D) (hx : A.inside x) (v : ℂ) (hv : ‖v‖ = 1) :
    Nonempty (A.Line x v) := by
  obtain ⟨a, ha, f, hf, he⟩ := A.maximal hx (show ‖-v‖ = 1 by rwa [norm_neg])
  obtain ⟨b, hb, g, hg, he'⟩ := A.maximal hx hv
  let p (t : ℝ) := if t < 0 then f (-t) else g t
  have before (t : ℝ) (ht : t < 0) : p t = f (-t) := by simp [p, ht]
  have after (t : ℝ) (ht : 0 ≤ t) : p t = g t := by simp [p, ht.not_gt]
  have len (s t : ℝ) (hs : -a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      dist (p s) (p t) ≤ t-s := by
    rcases lt_or_ge t 0 with hn | hp
    · rw [before _ (hst.trans_lt hn), before _ hn, dist_comm]
      have H := hf.length (-t) (-s) (by linarith) (by linarith) (by linarith)
      linarith
    rw [after _ hp]
    rcases lt_or_ge s 0 with hn | hp'
    · rw [before _ hn]
      have L := hf.length 0 (-s) le_rfl (by linarith) (by linarith)
      have R := hg.length 0 t le_rfl hp ht
      rw [hf.start, dist_comm] at L
      rw [hg.start] at R
      exact (dist_triangle _ x _).trans (by linarith)
    · rw [after _ hp']
      exact hg.length s t hp' hst ht
  refine ⟨-a, b, p, (after 0 le_rfl).trans hg.start, ⟨neg_neg_of_pos ha, hb⟩,
    ?_, ?_, ?_, ?_⟩
  · intro t hl hr
    rcases lt_or_ge t 0 with ht | ht
    · rw [before _ ht]
      exact hf.stay _ (by linarith) (by linarith)
    · rw [after _ ht]
      exact hg.stay _ ht hr
  · rw [before _ (neg_neg_of_pos ha), neg_neg, after _ hb.le]
    exact ⟨he, he'⟩
  · rintro t ⟨hl, hr⟩
    rcases lt_or_ge t 0 with ht | ht
    · rw [before _ ht, hf.proj _ (by linarith) (by linarith), neg_smul, smul_neg, neg_neg]
    · rw [after _ ht]
      exact hg.proj t ht hr
  · rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact len s t hs h ht'
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact len t s ht h hs'

end GilbertPollak.Plane.Atlas
end
end

/-! ## Contact -/
section
/-!
Local contact in one developed chart of the flat disk.

All linear functionals below are real-linear on the complex plane. A
support through the center c with slope L has height u c + L (z - c).
We only use maximality against perturbations agreeing with u in a
relative neighborhood of each point on the circumference.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak
open Metric Set
open scoped Topology

namespace Contact

/-- On a compact set, a small positive tilt makes a nonnegative function
strictly positive if the tilting function is positive at all zeros. -/
theorem strict_tilt {K : Set ℂ} (hK : IsCompact K) {f g : ℂ → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hn : ∀ z ∈ K, 0 ≤ f z) (hp : ∀ z ∈ K, f z = 0 → 0 < g z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, 0 < f z + ε * g z := by
  by_cases h : K.Nonempty
  · let w (z : ℂ) := (f z + max (g z) 0) / (1 + |g z|)
    have hw : ContinuousOn w K :=
      (hf.add (hg.sup continuousOn_const)).div (continuousOn_const.add hg.abs)
        (fun z _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)))
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hw
    have hpos : 0 < w x := by
      apply div_pos _ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
      rcases (hn x hx).eq_or_lt with he | ht
      · exact add_pos_of_nonneg_of_pos (hn x hx) ((hp x hx he.symm).trans_le (le_max_left _ _))
      · exact add_pos_of_pos_of_nonneg ht (le_max_right _ _)
    refine ⟨w x, hpos, ?_⟩
    intro z hz
    rcases lt_or_ge 0 (g z) with hg' | hg'
    · exact add_pos_of_nonneg_of_pos (hn z hz) (mul_pos hpos hg')
    have hle : w x ≤ (f z + max (g z) 0) / (1 + |g z|) := hmin hz
    rw [max_eq_right hg', add_zero, abs_of_nonpos hg'] at hle
    have hb := (le_div_iff₀ (show 0 < 1 + -g z by linarith)).mp hle
    linarith
  · exact ⟨1, zero_lt_one, fun z hz => (h ⟨z, hz⟩).elim⟩

/-- Every affine plane strictly higher at c meets or overtops u somewhere
on S. Equivalently, no such plane is strictly lower on all of S. -/
def NoRaise (u : ℂ → ℝ) (c : ℂ) (S : Set ℂ) : Prop :=
  ∀ (L : ℂ →L[ℝ] ℝ) (b : ℝ), 0 < b → ∃ z ∈ S, u z ≤ u c + b + L (z - c)

/-- A local replacement in a closed chart disk is admissible if convex,
continuous, and unchanged on a relative neighborhood of its boundary. -/
def MaximalAtCenter (u : ℂ → ℝ) (c : ℂ) (r : ℝ) : Prop :=
  ∀ v : ℂ → ℝ, ConvexOn ℝ (closedBall c r) v → ContinuousOn v (closedBall c r) →
    (∀ z ∈ sphere c r, v =ᶠ[𝓝[closedBall c r] z] u) → v c ≤ u c

variable {u : ℂ → ℝ} {c : ℂ} {r : ℝ}

theorem MaximalAtCenter.noRaise (hmax : MaximalAtCenter u c r)
    (hcv : ConvexOn ℝ (closedBall c r) u) (hu : ContinuousOn u (closedBall c r)) :
    NoRaise u c (sphere c r) := by
  intro L b hb
  by_contra h
  let a (z : ℂ) := L z + (u c + b - L c)
  have ha : ConvexOn ℝ (closedBall c r) a :=
    (L.toLinearMap.convexOn hcv.1).add_const _
  have hc : ContinuousOn a (closedBall c r) :=
    L.continuous.continuousOn.add continuousOn_const
  have he : ∀ z ∈ sphere c r, (u ⊔ a) =ᶠ[𝓝[closedBall c r] z] u := by
    intro z hz
    have hlt : a z < u z := by
      by_contra! hle
      apply h
      refine ⟨z, hz, ?_⟩
      unfold a at hle
      rw [map_sub]
      linarith
    have hmem := sphere_subset_closedBall hz
    exact (Filter.Tendsto.eventually_lt (hc z hmem) (hu z hmem) hlt).mono
      (fun _ hw => sup_eq_left.mpr hw.le)
  have hm := hmax (u ⊔ a) (hcv.sup ha) (hu.sup' hc) he
  have hle : a c ≤ u c := (le_sup_right : a c ≤ u c ⊔ a c).trans hm
  unfold a at hle
  linarith

section Replacement

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- At x the function is represented by a convex function of the
developed coordinates on a neighborhood. -/
def ConvexGerm (p : X → ℂ) (U : X → ℝ) (x : X) : Prop :=
  ∃ (V : Set ℂ) (v : ℂ → ℝ), V ∈ 𝓝 (p x) ∧ ConvexOn ℝ V v ∧
    U =ᶠ[𝓝 x] v ∘ p

/-- U is the greatest continuous locally convex function with its
prescribed data off the interior Ω. -/
structure Envelope (Ω : Set X) (p : X → ℂ) (U : X → ℝ) : Prop where
  continuous : Continuous U
  convex : ∀ x ∈ Ω, ConvexGerm p U x
  greatest : ∀ W : X → ℝ, Continuous W → (∀ x ∈ Ω, ConvexGerm p W x) →
    EqOn W U Ωᶜ → ∀ x, W x ≤ U x

/-- A disk chart needs only a continuous inverse branch e of p on the
closed disk, with open image of the open disk in X. Other sheets above
the same developed positions remain unchanged by the replacement. -/
theorem Envelope.maximal {Ω : Set X} {p : X → ℂ} {U : X → ℝ}
    (env : Envelope Ω p U) (hp : Continuous p) (e : ℂ → X)
    (hr : 0 < r) (he : ContinuousOn e (closedBall c r))
    (hdev : ∀ z ∈ closedBall c r, p (e z) = z)
    (hin : e '' closedBall c r ⊆ Ω) (ho : IsOpen (e '' ball c r)) :
    MaximalAtCenter (U ∘ e) c r := by
  classical
  intro v hv hcont hagree
  let F := e '' closedBall c r
  let O := e '' ball c r
  let W (x : X) := if x ∈ F then v (p x) else U x
  have hclosed : IsClosed F := ((isCompact_closedBall _ _).image_of_continuousOn he).isClosed
  have hoF : O ⊆ F := image_mono ball_subset_closedBall
  have hpO (x : X) (hx : x ∈ O) : p x ∈ ball c r := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [hdev _ (ball_subset_closedBall hz)]
  have heq_in (x : X) (hx : x ∈ O) : W =ᶠ[𝓝 x] v ∘ p := by
    exact (Filter.eventually_mem_set.mpr (ho.mem_nhds hx)).mono
      (fun _ hw => ite_eq_left (hoF hw))
  have heq_out (x : X) (hx : x ∉ O) : W =ᶠ[𝓝 x] U := by
    by_cases hF : x ∈ F
    · obtain ⟨z, hz, rfl⟩ := hF
      have hzs : z ∈ sphere c r :=
        le_antisymm (mem_closedBall.mp hz) (le_of_not_gt fun hlt => hx ⟨z, hlt, rfl⟩)
      have hnear : ∀ᶠ t in 𝓝 (p (e z)), t ∈ closedBall c r → v t = U (e t) := by
        rw [hdev z hz]
        exact eventually_nhdsWithin_iff.mp (hagree z hzs)
      refine ((hp.continuousAt (x := e z)).tendsto.eventually hnear).mono ?_
      intro y hy
      by_cases hyF : y ∈ F
      · unfold W
        rw [ite_eq_left hyF]
        obtain ⟨w, hw, rfl⟩ := hyF
        rw [hdev w hw] at hy ⊢
        exact hy hw
      · exact ite_eq_right hyF
    · exact (Filter.eventually_mem_set.mpr (hclosed.isOpen_compl.mem_nhds hF)).mono
        (fun _ hw => ite_eq_right hw)
  have hc : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ O
    · have hcv := hcont.continuousAt (closedBall_mem_nhds_of_mem (hpO x hx))
      exact (hcv.comp hp.continuousAt).congr (heq_in x hx).symm
    · exact env.continuous.continuousAt.congr (heq_out x hx).symm
  have hl : ∀ x ∈ Ω, ConvexGerm p W x := by
    intro x hx
    by_cases hO : x ∈ O
    · exact ⟨_, v, closedBall_mem_nhds_of_mem (hpO x hO), hv, heq_in x hO⟩
    · obtain ⟨V, w, hV, hw, heq⟩ := env.convex x hx
      exact ⟨V, w, hV, hw, (heq_out x hO).trans heq⟩
  have hb : EqOn W U Ωᶜ := by
    intro x hx
    exact ite_eq_right (fun h => hx (hin h))
  have h := env.greatest W hc hl hb (e c)
  have hcc : c ∈ closedBall c r := mem_closedBall_self hr.le
  unfold W at h
  rw [ite_eq_left (show e c ∈ F from mem_image_of_mem _ hcc), hdev c hcc] at h
  exact h

end Replacement

/-- A support at the center forces a contact on S in every closed
tangential half-space of every supporting hyperplane of the contacts.
This version works for any compact test set S. -/
theorem contact_on_support {S : Set ℂ} (hS : IsCompact S)
    (hu : ContinuousOn u S) (h : NoRaise u c S)
    (L N T : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ S, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ S, u z = u c + L (z - c) → 0 ≤ N (z - c)) :
    ∃ z ∈ S, u z = u c + L (z - c) ∧ N (z - c) = 0 ∧ T (z - c) ≤ 0 := by
  by_contra hmiss
  let f (z : ℂ) := u z - (u c + L (z - c))
  let K := {z ∈ S | f z = 0}
  have hsub : K ⊆ S := fun _ hz => hz.1
  have hcont (M : ℂ →L[ℝ] ℝ) : Continuous (fun z => M (z - c)) :=
    M.continuous.comp (continuous_id.sub continuous_const)
  have hf : ContinuousOn f S := hu.sub (continuousOn_const.add (hcont L).continuousOn)
  have hk : IsCompact K :=
    hS.of_isClosed_subset (hS.isClosed.isClosed_eq hf continuousOn_const) hsub
  have hn' : ∀ z ∈ K, 0 ≤ N (z - c) :=
    fun z hz => hn z hz.1 (sub_eq_zero.mp hz.2)
  have ht : ∀ z ∈ K, N (z - c) = 0 → 0 < T (z - c) := by
    intro z hz he
    exact lt_of_not_ge (fun hle => hmiss ⟨z, hz.1, sub_eq_zero.mp hz.2, he, hle⟩)
  obtain ⟨ε, _, hε⟩ := strict_tilt hk (hcont N).continuousOn (hcont T).continuousOn hn' ht
  let M := N + ε • T
  have hpos : ∀ z ∈ S, f z = 0 → 0 < M (z - c) := fun z hz he => hε z ⟨hz, he⟩
  obtain ⟨δ, _, hδ⟩ := strict_tilt hS hf (hcont M).continuousOn
    (fun z hz => sub_nonneg.mpr (hl z hz)) hpos
  let w (z : ℂ) := f z + δ * M (z - c)
  have hw : ContinuousOn w S := hf.add (continuousOn_const.mul (hcont M).continuousOn)
  obtain ⟨y, hy, _⟩ := h 0 1 zero_lt_one
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨y, hy⟩ hw
  obtain ⟨z, hz, hle⟩ := h (L - δ • M) (w x / 2) (half_pos (hδ x hx))
  have hlower : w x ≤ f z + δ * M (z - c) := hmin hz
  have hxp : 0 < w x := hδ x hx
  change u z ≤ u c + w x / 2 + (L (z - c) - δ * M (z - c)) at hle
  unfold f at hlower
  linarith

/-- Coordinates in units of the nonzero radius vector q. -/
def normal (q : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ q⁻¹)

def tangent (q : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ q⁻¹)

variable {q : ℂ}

private theorem axis_point (hq : q ≠ 0) {z : ℂ} (hz : z ∈ sphere c ‖q‖)
    (hi : normal q (z - c) = 0) :
    z = c + tangent q (z - c) • q ∧ |tangent q (z - c)| = 1 := by
  let x := q⁻¹ * (z - c)
  change x.im = 0 at hi
  have he : (x.re : ℂ) = x := by simpa [hi] using Complex.re_add_im x
  have hd : ‖z - c‖ = ‖q‖ := by simpa [mem_sphere, dist_eq_norm] using hz
  change z = c + x.re • q ∧ |x.re| = 1
  constructor
  · rw [Complex.real_smul, he]
    change z = c + q⁻¹ * (z - c) * q
    rw [mul_comm _ q, mul_inv_cancel_left₀ hq, add_sub_cancel]
  · have hn : ‖x‖ = 1 := by
      unfold x
      rw [norm_mul, norm_inv, hd, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he, hn]

/-- Both antipodes are forced, using only data on the circumference and
the prohibition on raising the center by a tilted affine plane. -/
theorem antipodal_contacts (hq : q ≠ 0)
    (hu : ContinuousOn u (sphere c ‖q‖)) (h : NoRaise u c (sphere c ‖q‖))
    (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ sphere c ‖q‖, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ sphere c ‖q‖, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) :
    u (c - q) = u c + L (c - q - c) ∧ u (c + q) = u c + L (c + q - c) := by
  have hit := fun T => contact_on_support (isCompact_sphere _ _) hu h L (normal q) T hl hn
  constructor
  · obtain ⟨z, hz, he, hi, ht⟩ := hit (tangent q)
    obtain ⟨hcoord, hnorm⟩ := axis_point hq hz hi
    rw [abs_of_nonpos ht] at hnorm
    have hx : tangent q (z - c) = -1 := by linarith
    rw [hx, neg_one_smul, ← sub_eq_add_neg] at hcoord
    rwa [hcoord] at he
  · obtain ⟨z, hz, he, hi, ht⟩ := hit (-tangent q)
    obtain ⟨hcoord, hnorm⟩ := axis_point hq hz hi
    change -tangent q (z - c) ≤ 0 at ht
    rw [abs_of_nonneg (neg_nonpos.mp ht)] at hnorm
    rw [hnorm, one_smul] at hcoord
    rwa [hcoord] at he

/-- The gap to a lower support is convex, hence zero all along the
segment joining any two contact points. -/
theorem contact_segment {D : Set ℂ} (hcv : ConvexOn ℝ D u) (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ D, u c + L (z - c) ≤ u z)
    {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hex : u x = u c + L (x - c)) (hey : u y = u c + L (y - c)) :
    ∀ z ∈ segment ℝ x y, u z = u c + L (z - c) := by
  let a (z : ℂ) := L z + (u c - L c)
  have he (z : ℂ) : u c + L (z - c) = a z := by
    unfold a
    rw [map_sub]
    linarith
  have ha : ConcaveOn ℝ D a := (L.toLinearMap.concaveOn hcv.1).add_const _
  intro z hz
  have hle : u z - a z ≤ max (u x - a x) (u y - a y) :=
    (hcv.sub ha).le_on_segment hx hy hz
  rw [← he, ← he, ← he, hex, hey, sub_self, sub_self, max_self] at hle
  exact le_antisymm (sub_nonpos.mp hle) (hl z (hcv.1.segment_subset hx hy hz))

/-- The local contact diameter lemma. The contact set with a lower
support lies on one side of the line c + ℝq. If the function admits
no local convex raising at c, its whole diameter lies in contact. -/
theorem diameter (hq : q ≠ 0) (hmax : MaximalAtCenter u c ‖q‖)
    (hcv : ConvexOn ℝ (closedBall c ‖q‖) u) (hu : ContinuousOn u (closedBall c ‖q‖))
    (L : ℂ →L[ℝ] ℝ)
    (hl : ∀ z ∈ closedBall c ‖q‖, u c + L (z - c) ≤ u z)
    (hn : ∀ z ∈ sphere c ‖q‖, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) :
    ∀ z ∈ segment ℝ (c - q) (c + q), u z = u c + L (z - c) := by
  obtain ⟨hm, hp⟩ := antipodal_contacts hq (hu.mono sphere_subset_closedBall)
    (hmax.noRaise hcv hu) L (fun z hz => hl z (sphere_subset_closedBall hz)) hn
  have hx : c - q ∈ closedBall c ‖q‖ := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  have hy : c + q ∈ closedBall c ‖q‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact contact_segment hcv L hl hx hy hm hp

/-- A convex function on a closed disk of positive radius has a lower
support at its center. Separate the center of the graph from the open
strict epigraph and use continuity only to reach the boundary. -/
theorem supporting_plane (hr : 0 < r)
    (hcv : ConvexOn ℝ (closedBall c r) u) (hu : ContinuousOn u (closedBall c r)) :
    ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ closedBall c r, u c + L (z - c) ≤ u z := by
  let E := {p : ℂ × ℝ | p.1 ∈ ball c r ∧ u p.1 < p.2}
  have hc : Convex ℝ E :=
    (hcv.subset ball_subset_closedBall (convex_ball _ _)).convex_strict_epigraph
  have ho : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hB : {w : ℂ × ℝ | w.1 ∈ ball c r} ∈ 𝓝 p :=
      (isOpen_ball.preimage continuous_fst).mem_nhds hp.1
    have hat := hu.continuousAt (closedBall_mem_nhds_of_mem hp.1)
    have hlt : ∀ᶠ w : ℂ × ℝ in 𝓝 p, u w.1 < w.2 :=
      (hat.comp continuousAt_fst).eventually_lt continuousAt_snd hp.2
    exact Filter.inter_mem hB hlt
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open hc ho
    (show (c, u c) ∉ E from fun he => (lt_irrefl _ he.2))
  let m := F (0, 1)
  let P := F.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have he (z : ℂ) (t : ℝ) : F (z, t) = P z + t * m := by
    have eq : (z, t) = ((z, 0) : ℂ × ℝ) + t • ((0, 1) : ℂ × ℝ) := by
      ext <;> simp
    rw [eq, map_add, map_smul]
    rfl
  have hm : 0 < m := by
    have h := hF (c, u c + 1) ⟨mem_ball_self hr, lt_add_one _⟩
    rw [he, he] at h
    linarith
  let L : ℂ →L[ℝ] ℝ := (-m⁻¹) • P
  have hs : ∀ z ∈ ball c r, u c + L (z - c) ≤ u z := by
    intro z hz
    by_contra! hlt
    have h := hF (z, u c + L (z - c)) ⟨hz, hlt⟩
    rw [he, he, add_mul] at h
    have heq : L (z - c) * m = -(P z - P c) := by
      change (-m⁻¹ * P (z - c)) * m = _
      rw [map_sub, mul_comm (-m⁻¹), mul_assoc, neg_mul, inv_mul_cancel₀ hm.ne', mul_neg_one]
    rw [heq] at h
    linarith
  have hclosed : IsClosed {z ∈ closedBall c r | u c + L (z - c) ≤ u z} :=
    isClosed_closedBall.isClosed_le
      (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn hu
  have hin : ball c r ⊆ {z ∈ closedBall c r | u c + L (z - c) ≤ u z} :=
    fun z hz => ⟨ball_subset_closedBall hz, hs z hz⟩
  have hcl := closure_minimal hin hclosed
  rw [closure_ball c hr.ne'] at hcl
  exact ⟨L, fun z hz => (hcl hz).2⟩

/-- Express a real-linear functional using the oriented imaginary
coordinate. This makes the direction compact after normalization. -/
private theorem as_im (F : ℂ →L[ℝ] ℝ) :
    ∃ v : ℂ, ∀ z, (v * z).im = F z := by
  refine ⟨(F Complex.I : ℂ) + (F 1 : ℂ) * Complex.I, ?_⟩
  intro z
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have hF := congrArg F he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hF
  rw [← hF]
  simp [Complex.mul_im, Complex.mul_re, mul_comm, add_comm]

/-- Every boundary point of a closed convex set in the plane admits a
supporting direction. This covers contact sets of empty interior too. -/
theorem supporting_line {K : Set ℂ} (hK : IsClosed K) (hcv : Convex ℝ K)
    (hc : c ∈ K) (hb : c ∉ interior K) (hr : 0 < r) :
    ∃ q : ℂ, ‖q‖ = r ∧ ∀ z ∈ K, 0 ≤ normal q (z - c) := by
  let B := sphere (0 : ℂ) 1
  let A := {p : ℂ × B | ∀ z ∈ K, 0 ≤ (p.2.val * (z - p.1)).im}
  have ha : IsClosed A := by
    simp only [A, ofPred_forall]
    refine isClosed_iInter (fun z => isClosed_iInter (fun _ => ?_))
    exact isClosed_le continuous_const (Complex.continuous_im.comp
      ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.sub continuous_fst)))
  have hs : Kᶜ ⊆ Prod.fst '' A := by
    intro x hx
    obtain ⟨F, b, hxb, hbF⟩ := geometric_hahn_banach_point_closed hcv hK hx
    obtain ⟨v, hv⟩ := as_im F
    have hpos (z : ℂ) (hz : z ∈ K) : 0 < (v * (z - x)).im := by
      rw [hv, map_sub]
      exact sub_pos.mpr (hxb.trans (hbF z hz))
    have hv0 : v ≠ 0 := by
      intro he
      simpa [he] using hpos c hc
    let n := ‖v‖⁻¹ • v
    have hn : n ∈ B := by
      change dist n 0 = 1
      rw [dist_zero_right, show n = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    refine ⟨(x, ⟨n, hn⟩), ?_, rfl⟩
    intro z hz
    change 0 ≤ (n * (z - x)).im
    unfold n
    rw [smul_mul_assoc, Complex.smul_im, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (hpos z hz).le
  have hcl := closure_minimal hs (isClosedMap_fst_of_compactSpace A ha)
  rw [closure_compl] at hcl
  obtain ⟨⟨x, ⟨n, hn⟩⟩, hA, hx⟩ := hcl hb
  change x = c at hx
  subst x
  have hn1 : ‖n‖ = 1 := by simpa [B, mem_sphere] using hn
  refine ⟨(r : ℂ) * n⁻¹, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_inv, hn1,
      inv_one, mul_one]
  · intro z hz
    have hzn : 0 ≤ (n * (z - c)).im := hA z hz
    change 0 ≤ (((r : ℂ) * n⁻¹)⁻¹ * (z - c)).im
    rw [mul_inv, inv_inv, mul_assoc, ← Complex.ofReal_inv, ← Complex.real_smul,
      Complex.smul_im, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) hzn

/-- Local affinity is expressed on an ordinary open neighborhood of z. -/
def AffineNear (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ A : ℂ →L[ℝ] ℝ, ∀ᶠ y in 𝓝 z, u y = u z + A (y - z)

/-- At an interior contact point, affinity on a neighborhood would force
the whole neighborhood into the contact set. Use opposite points of
that neighborhood to get both inequalities. -/
theorem affine_contact_interior {D : Set ℂ} {z : ℂ}
    (L : ℂ →L[ℝ] ℝ) (hl : ∀ y ∈ D, u c + L (y - c) ≤ u y)
    (hz : D ∈ 𝓝 z) (he : u z = u c + L (z - c)) (ha : AffineNear u z) :
    z ∈ interior {y ∈ D | u y = u c + L (y - c)} := by
  obtain ⟨A, hA⟩ := ha
  have hh : ∀ᶠ y in 𝓝 z, y ∈ D ∧ u y = u z + A (y - z) :=
    (Filter.eventually_mem_set.mpr hz).and hA
  have hm : Filter.Tendsto (fun y => z + (z - y)) (𝓝 z) (𝓝 z) := by
    have hc : Continuous (fun y : ℂ => z + (z - y)) :=
      continuous_const.add (continuous_const.sub continuous_id)
    simpa using hc.continuousAt (x := z) |>.tendsto
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (hh.and (hm.eventually hh)) ?_
  rintro y ⟨⟨hy, h1⟩, ⟨hy', h2⟩⟩
  refine ⟨hy, le_antisymm ?_ (hl y hy)⟩
  have h3 := hl _ hy'
  simp only [map_sub, map_add] at h1 h2 h3 he ⊢
  linarith

private theorem supporting_line_excludes_interior {K : Set ℂ} {z : ℂ}
    (hq : q ≠ 0) (hn : ∀ w ∈ K, 0 ≤ normal q (w - c))
    (hz : normal q (z - c) = 0) : z ∉ interior K := by
  have hnz : normal q ≠ 0 := by
    have hI : normal q (q * Complex.I) = 1 := by
      change (q⁻¹ * (q * Complex.I)).im = 1
      rw [inv_mul_cancel_left₀ hq, Complex.I_im]
    intro he
    rw [he] at hI
    exact zero_ne_one hI
  have hs : normal q '' interior K ⊆ Ici (normal q c) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hn w (interior_subset hw)
    rwa [map_sub, sub_nonneg] at hw'
  have him := interior_maximal hs ((normal q).isOpenMap_of_ne_zero hnz _ isOpen_interior)
  rw [interior_Ici] at him
  intro hi
  have hlt : normal q c < normal q z := him (mem_image_of_mem _ hi)
  rw [map_sub, sub_eq_zero] at hz
  exact hlt.ne hz.symm

/-- Full local propagation at a nonaffine point. Neither a supporting
plane nor a supporting line is assumed. The contact diameter is
nonaffine at every point in the open disk. -/
theorem nonaffine_diameter (hr : 0 < r)
    (hmax : MaximalAtCenter u c r) (hcv : ConvexOn ℝ (closedBall c r) u)
    (hu : ContinuousOn u (closedBall c r)) (hna : ¬ AffineNear u c) :
    ∃ (q : ℂ) (L : ℂ →L[ℝ] ℝ), ‖q‖ = r ∧
      (∀ z ∈ closedBall c r, u c + L (z - c) ≤ u z) ∧
      (∀ z ∈ closedBall c r, u z = u c + L (z - c) → 0 ≤ normal q (z - c)) ∧
      ∀ z ∈ segment ℝ (c - q) (c + q), u z = u c + L (z - c) ∧
        (z ∈ ball c r → ¬ AffineNear u z) := by
  obtain ⟨L, hl⟩ := supporting_plane hr hcv hu
  let K := {z ∈ closedBall c r | u z = u c + L (z - c)}
  have hk : IsClosed K := isClosed_closedBall.isClosed_eq hu
    (continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn
  have hkc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    exact ⟨hcv.1 hx.1 hy.1 ha hb hab,
      contact_segment hcv L hl hx.1 hy.1 hx.2 hy.2 _ ⟨a, b, ha, hb, hab, rfl⟩⟩
  have hc : c ∈ K := ⟨mem_closedBall_self hr.le, by simp⟩
  have hb : c ∉ interior K := by
    intro hint
    exact hna ⟨L, (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hint)).mono
      (fun z hz => hz.2)⟩
  obtain ⟨q, hqr, hn⟩ := supporting_line hk hkc hc hb hr
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hqr.trans_ne hr.ne')
  refine ⟨q, L, hqr, hl, (fun z hz he => hn z ⟨hz, he⟩), ?_⟩
  subst r
  have hd := diameter hq hmax hcv hu L hl (fun z hz he => hn z ⟨sphere_subset_closedBall hz, he⟩)
  intro z hz
  refine ⟨hd z hz, ?_⟩
  intro hzo ha
  have hi : z ∈ interior K :=
    affine_contact_interior L hl (closedBall_mem_nhds_of_mem hzo) (hd z hz) ha
  have hq0 : normal q q = 0 := by
    change (q⁻¹ * q).im = 0
    rw [inv_mul_cancel₀ hq, Complex.one_im]
  have hline : normal q (z - c) = 0 := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hq0, add_zero, sub_zero]
    rw [← add_mul, hab, one_mul, sub_self]
  exact supporting_line_excludes_interior hq hn hline hi

private theorem line_segment {s t : ℝ} (c d : ℂ) (ht : |t| ≤ s) :
    c + t • d ∈ segment ℝ (c - s • d) (c + s • d) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ :=
    Icc_subset_segment (show t ∈ Icc (-s) s from abs_le.mp ht)
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [sub_eq_add_neg, ← neg_smul, smul_add, smul_add, add_add_add_comm, ← add_smul,
      hab, one_smul, smul_smul, smul_smul, ← add_smul]
  rw [smul_eq_mul, smul_eq_mul] at he
  rw [he]

private theorem parallel_radius {d : ℂ} (hd : ‖d‖ = 1) (hr : 0 < r)
    (hqr : ‖q‖ = r) (hn : normal q d = 0) : r • d = q ∨ r • d = -q := by
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hqr.trans_ne hr.ne')
  have hz : r • d ∈ sphere (0 : ℂ) ‖q‖ := by
    rw [mem_sphere, dist_zero_right, norm_smul, hd, Real.norm_of_nonneg hr.le, mul_one, hqr]
  have hi : normal q (r • d - 0) = 0 := by rw [sub_zero, map_smul, hn, smul_zero]
  obtain ⟨he, he'⟩ := axis_point hq hz hi
  rw [zero_add] at he
  rcases le_total 0 (tangent q (r • d - 0)) with h | h
  · rw [abs_of_nonneg h] at he'
    rw [he', one_smul] at he
    exact .inl he
  · rw [abs_of_nonpos h] at he'
    have hm : tangent q (r • d - 0) = -1 := by linarith
    rw [hm, neg_one_smul] at he
    exact .inr he

/-- Continuation in a new chart. Two points of a short straight contact
segment suffice to force the same direction and scalar slope on the
entire diameter, even if a different support plane is chosen here. -/
theorem extend_contact (hr : 0 < r)
    (hmax : MaximalAtCenter u c r) (hcv : ConvexOn ℝ (closedBall c r) u)
    (hu : ContinuousOn u (closedBall c r)) (hna : ¬ AffineNear u c)
    {d : ℂ} (hd : ‖d‖ = 1) {s m : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hm : u (c - s • d) = u c - s * m) (hp : u (c + s • d) = u c + s * m) :
    ∀ t : ℝ, |t| ≤ r → u (c + t • d) = u c + t * m ∧
      (|t| < r → ¬ AffineNear u (c + t • d)) := by
  obtain ⟨p, L, hpr, hl, hn, hseg⟩ := nonaffine_diameter hr hmax hcv hu hna
  have hx : c - s • d ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
        norm_smul, hd, Real.norm_of_nonneg hs.le, mul_one]
    exact hsr
  have hy : c + s • d ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hd,
        Real.norm_of_nonneg hs.le, mul_one]
    exact hsr
  have hL : L d = m := by
    have h1 := hl _ hx
    have h2 := hl _ hy
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hm, hp] at h1 h2
    exact mul_left_cancel₀ hs.ne' (show s * L d = s * m by linarith)
  have he1 : u (c - s • d) = u c + L (c - s • d - c) := by
    simp only [hm, map_sub, map_smul, smul_eq_mul, hL]
    linarith
  have he2 : u (c + s • d) = u c + L (c + s • d - c) := by
    rw [hp, add_sub_cancel_left, map_smul, smul_eq_mul, hL]
  have hN : normal p d = 0 := by
    have h1 := hn _ hx he1
    have h2 := hn _ hy he2
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    exact (mul_eq_zero.mp (show s * normal p d = 0 by linarith)).resolve_left hs.ne'
  intro t ht
  have hz := line_segment c d ht
  have hline : c + t • d ∈ segment ℝ (c - p) (c + p) := by
    rcases parallel_radius hd hr hpr hN with he | he
    · rwa [he] at hz
    · rwa [he, sub_neg_eq_add, ← sub_eq_add_neg, segment_symm] at hz
  obtain ⟨he, ha⟩ := hseg _ hline
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, hL] at he
  refine ⟨he, fun hlt => ha ?_⟩
  rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_eq_abs]

/-- Local evidence along an arclength-parametrized straight line. The
function f records the values along the line and P records failure of
local affinity in two dimensions. Different chart centers may use
different copies of the plane. No global embedding is required. -/
structure LineChart (f : ℝ → ℝ) (P : ℝ → Prop) (x : ℝ) where
  u : ℂ → ℝ
  c : ℂ
  d : ℂ
  unit : ‖d‖ = 1
  r : ℝ
  positive : 0 < r
  convex : ConvexOn ℝ (closedBall c r) u
  continuous : ContinuousOn u (closedBall c r)
  maximal : ∀ y s, 0 < s → closedBall y s ⊆ closedBall c r → MaximalAtCenter u y s
  trace : ∀ t, |t - x| < r → f t = u (c + (t - x) • d)
  nonaffine : ∀ t, |t - x| < r → (P t ↔ ¬ AffineNear u (c + (t - x) • d))

variable {f : ℝ → ℝ} {P : ℝ → Prop} {x b m : ℝ}

/-- The uniform-radius argument. At a limit of straight contact
intervals, use a single chart about the limit, then a smaller
disk centered at a nearby point of one interval. -/
theorem LineChart.at_limit (A : LineChart f P x)
    (hx : x ∈ closure (interior {t : ℝ | f t = b + t * m ∧ P t})) :
    x ∈ interior {t : ℝ | f t = b + t * m ∧ P t} := by
  let R := A.r / 2
  have hR : 0 < R := half_pos A.positive
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx R hR
  have hdist : |y - x| < R := by rwa [dist_comm, Real.dist_eq] at hxy
  let Y := A.c + (y - x) • A.d
  have hsub : closedBall Y R ⊆ closedBall A.c A.r := by
    apply closedBall_subset_closedBall'
    unfold Y
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, A.unit, mul_one, Real.norm_eq_abs]
    unfold R at *
    linarith
  have local_data (t : ℝ) (ht : |t| < R) :
      f (y + t) = A.u (Y + t • A.d) ∧ (P (y + t) ↔ ¬ AffineNear A.u (Y + t • A.d)) := by
    have hlt : |y + t - x| < A.r := by
      rw [show y + t - x = (y - x) + t by linarith]
      refine (abs_add_le _ _).trans_lt ?_
      unfold R at *
      linarith
    have he : Y + t • A.d = A.c + (y + t - x) • A.d := by
      unfold Y
      rw [add_assoc, ← add_smul, show y - x + t = y + t - x by linarith]
    rw [he]
    exact ⟨A.trace _ hlt, A.nonaffine _ hlt⟩
  have hy' := interior_subset hy
  change f y = b + y * m ∧ P y at hy'
  have h0 := local_data 0 (by simpa using hR)
  simp only [add_zero, zero_smul] at h0
  have he0 : A.u Y = b + y * m := h0.1.symm.trans hy'.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hsR, hsε⟩ := lt_min_iff.mp hs'
  have he (t : ℝ) (ht : |t| ≤ s) : A.u (Y + t • A.d) = A.u Y + t * m := by
    have hin : y + t ∈ ball y ε := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact ht.trans_lt hsε
    have hh : f (y + t) = b + (y + t) * m := (hball hin).1
    rw [← (local_data t (ht.trans_lt hsR)).1, hh, he0, add_mul, add_assoc]
  have hm : A.u (Y - s • A.d) = A.u Y - s * m := by
    simpa [sub_eq_add_neg] using he (-s) (by rw [abs_neg, abs_of_pos hs])
  have hp := he s (by rw [abs_of_pos hs])
  have hext := extend_contact hR (A.maximal Y R hR hsub)
    (A.convex.subset hsub (convex_closedBall _ _)) (A.continuous.mono hsub)
    (h0.2.mp hy'.2) A.unit hs hsR.le hm hp
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (isOpen_ball.mem_nhds (show x ∈ ball y R from hxy)) ?_
  intro z hz
  have ht : |z - y| < R := by rwa [mem_ball, Real.dist_eq] at hz
  obtain ⟨hvalue, hP⟩ := local_data _ ht
  rw [add_sub_cancel] at hvalue hP
  obtain ⟨heq, hna⟩ := hext _ ht.le
  refine ⟨?_, hP.mpr (hna ht)⟩
  rw [hvalue, heq, he0, sub_mul]
  linarith

/-- A nonaffine straight contact interval propagates through the entire
connected parameter domain. This is the continuation step in the open
disk, with chart data only along the line being followed. -/
theorem propagate {I : Set ℝ} (hI : IsPreconnected I)
    (charts : ∀ x ∈ I, Nonempty (LineChart f P x))
    (start : ∃ t ∈ I, ∀ᶠ s in 𝓝 t, f s = b + s * m ∧ P s) :
    ∀ x ∈ I, f x = b + x * m ∧ P x := by
  let S := {t : ℝ | f t = b + t * m ∧ P t}
  obtain ⟨t, ht, hnear⟩ := start
  have hne : (I ∩ interior S).Nonempty :=
    ⟨t, ht, mem_interior_iff_mem_nhds.mpr hnear⟩
  have hcl : closure (interior S) ∩ I ⊆ interior S := by
    intro x hx
    obtain ⟨A⟩ := charts x hx.2
    exact A.at_limit hx.1
  have hsub := hI.subset_of_closure_inter_subset isOpen_interior hne hcl
  intro x hx
  have h := interior_subset (hsub hx)
  exact h

end Contact
end GilbertPollak
end
end
