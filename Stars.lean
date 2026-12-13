import GilbertPollak
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Local planar tests on the constructed family of triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Sheets
open Set Metric Filter
open scoped Classical Topology

variable {D : Type} {B : Sheets D} {x y : D} {K : Set ℂ}

/-- A test for a full disk or a half disk using just the images of the
tiles through x and their pairwise intersections. -/
structure Tiling (B : Sheets D) (x : D) (K : Set ℂ) where
  r : ℝ
  pos : 0 < r
  zero : 0 ∈ K
  cover : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∃ T ∈ B.tiles, x ∈ T ∧ B.p x + z ∈ B.p '' T
  meet : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ T ∈ B.tiles, x ∈ T → ∀ U ∈ B.tiles, x ∈ U →
    B.p x + z ∈ B.p '' T → B.p x + z ∈ B.p '' U → B.p x + z ∈ B.p '' (T ∩ U)
  bound : ∀ T ∈ B.tiles, x ∈ T → ∀ z ∈ ball (0 : ℂ) r, B.p x + z ∈ B.p '' T → z ∈ K

namespace Tiling
variable (H : B.Tiling x K)

theorem one (z : ℂ) (hz : z ∈ ball (0 : ℂ) H.r ∩ K) :
    ∃! y, B.Near x y ∧ B.p y = B.p x + z := by
  obtain ⟨T,ht,hx,y,hy,he⟩ := H.cover z hz
  refine ⟨y,⟨⟨T,ht,hx,hy⟩,he⟩,?_⟩
  rintro w ⟨⟨U,hu,hx',hw⟩,he'⟩
  obtain ⟨v,⟨hv,hv'⟩,eq⟩ := H.meet z hz T ht hx U hu hx' ⟨y,hy,he⟩ ⟨w,hw,he'⟩
  exact (B.injective U hu hw hv' (he'.trans eq.symm)).trans
    (B.injective T ht hv hy (eq.trans he.symm))

def lift (z : ℂ) :=
  if hz : z ∈ ball (0 : ℂ) H.r ∩ K then (H.one z hz).choose else x

theorem spec (z : ℂ) (hz : z ∈ ball (0 : ℂ) H.r ∩ K) :
    B.Near x (H.lift z) ∧ B.p (H.lift z) = B.p x + z := by
  rw [lift,dite_eq_left hz]
  exact (H.one z hz).choose_spec.1

def window : B.Window x K where
  r := H.r
  pos := H.pos
  lift := H.lift
  center := by
    obtain ⟨hn,he⟩ := H.spec 0 ⟨mem_ball_self H.pos,H.zero⟩
    exact (B.near_eq hn (by rw [he,add_zero])).symm
  locality z hz := (H.spec z hz).1
  dev z hz := (H.spec z hz).2
  unique z hz y hn he := (H.one z hz).unique ⟨hn,he⟩ (H.spec z hz)
  around := by
    rintro y ⟨T,ht,hx,hy⟩ hd
    exact H.bound T ht hx _ (by rwa [mem_ball,dist_zero_right,← dist_eq_norm])
      ⟨y,hy,by rw [add_sub_cancel]⟩

end Tiling

/-- Two points in a common convex tile have a straight lifted segment. -/
theorem edge_of_near (h : B.Near x y) : Nonempty (B.Edge x y) := by
  obtain ⟨T,ht,hx,hy⟩ := h
  have H (t : ℝ) : ∃ w ∈ T, t ∈ Icc (0 : ℝ) 1 → B.p w = B.p x + t • (B.p y - B.p x) := by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨w,hw,he⟩ := B.convex T ht (show B.p x ∈ B.p '' T from ⟨x,hx,rfl⟩)
        (show B.p y ∈ B.p '' T from ⟨y,hy,rfl⟩) (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)
      exact ⟨w,hw,fun _ => by rw [he]; module⟩
    · exact ⟨x,hx,fun hh => (h hh).elim⟩
  choose f hf he using H
  refine ⟨⟨f,B.injective T ht (hf 0) hx ?_,B.injective T ht (hf 1) hy ?_,
    ⟨T,ht,fun t _ => hf t⟩,he⟩⟩
  · rw [he 0 ⟨le_rfl,zero_le_one⟩,zero_smul,add_zero]
  · rw [he 1 ⟨zero_le_one,le_rfl⟩,one_smul,add_sub_cancel]

def direction (a b t : ℝ) : ℂ := ⟨Real.cos (a+b*t),Real.sin (a+b*t)⟩

theorem unit_direction (a b t : ℝ) : ‖direction a b t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simpa only [direction,sq,one_mul] using Real.cos_sq_add_sin_sq (a+b*t)

theorem direction_wedge (a b t w : ℝ) :
    wedge (direction a b t) (direction a b w) = Real.sin (b*(w-t)) := by
  rw [show b*(w-t) = a+b*w-(a+b*t) by ring,Real.sin_sub]
  simp only [direction,wedge]
  ring

theorem direction_order (a b t w : ℝ) (hb : 0 < b) (h : t < w) (hd : b*(w-t) < Real.pi) :
    0 < wedge (direction a b t) (direction a b w) := by
  rw [direction_wedge]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hb (sub_pos.mpr h)) hd

theorem local_direction (a b t : ℝ) (hb : 0 < b) :
    ∀ᶠ w in 𝓝 t, (t < w → 0 < wedge (direction a b t) (direction a b w)) ∧
      (w < t → wedge (direction a b t) (direction a b w) < 0) := by
  have h : Continuous (fun w : ℝ => b*(w-t)) := by fun_prop
  have g : Continuous (fun w : ℝ => b*(t-w)) := by fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds (show b*(t-t) < Real.pi by
    simpa using Real.pi_pos)), g.continuousAt.eventually (gt_mem_nhds
      (show b*(t-t) < Real.pi by simpa using Real.pi_pos))] with w hw hw'
  refine ⟨fun htw => direction_order _ _ _ _ hb htw hw,fun hwt => ?_⟩
  have hh := direction_order a b w t hb hwt hw'
  unfold wedge at *
  linarith

end GilbertPollak.Plane.Sheets
#print axioms GilbertPollak.Plane.Sheets.Tiling.window
#print axioms GilbertPollak.Plane.Sheets.edge_of_near
#print axioms GilbertPollak.Plane.Sheets.local_direction


namespace GilbertPollak.Plane.Sheets
open Set Metric Filter
open scoped Classical Topology

variable {D : Type} {B : Sheets D} {x : D} {I : D → Prop} {F G : Set D}

/-- An unwrapped angular interval at a boundary mark. Each tile meets
the link in an interval narrower than a half turn, possibly empty.
There is no upper bound on the total angle b. -/
structure Sectors (B : Sheets D) (I : D → Prop) (x : D) (F G : Set D) where
  r : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < r
  turn : 0 < b
  lo : Set D → ℝ
  hi : Set D → ℝ
  small : ∀ T ∈ B.tiles, b * (hi T - lo T) < Real.pi
  origin : ∀ T ∈ B.tiles, lo T ≤ hi T → x ∈ T
  point : ∀ s ∈ Ioc 0 r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ y,
    B.p y = B.p x + s • direction a b t ∧
    (∀ T ∈ B.tiles, y ∈ T ↔ t ∈ Icc (lo T) (hi T)) ∧
    (t = 0 → y ∈ F) ∧ (t = 1 → y ∈ G) ∧ (t ∈ Ioo (0 : ℝ) 1 → I y)
  cover : ∀ T ∈ B.tiles, x ∈ T → ∀ y ∈ T, I y → dist (B.p y) (B.p x) < r →
    ∃ s ∈ Ioc 0 r, ∃ t ∈ Ioo (0 : ℝ) 1, t ∈ Icc (lo T) (hi T) ∧
      B.p y = B.p x + s • direction a b t

namespace Sectors
variable (H : B.Sectors I x F G)

def lift (s t : ℝ) : D :=
  if h : s ∈ Ioc 0 H.r ∧ t ∈ Icc (0 : ℝ) 1 then (H.point s h.1 t h.2).choose else x

theorem spec {s t : ℝ} (hs : s ∈ Ioc 0 H.r) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.p (H.lift s t) = B.p x + s • direction H.a H.b t ∧
    (∀ T ∈ B.tiles, H.lift s t ∈ T ↔ t ∈ Icc (H.lo T) (H.hi T)) ∧
    (t = 0 → H.lift s t ∈ F) ∧ (t = 1 → H.lift s t ∈ G) ∧
      (t ∈ Ioo (0 : ℝ) 1 → I (H.lift s t)) := by
  rw [lift,dite_eq_left (And.intro hs ht)]
  exact (H.point s hs t ht).choose_spec

theorem distinct {s t w : ℝ} (hs : s ∈ Ioc 0 H.r)
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (lt : t < w)
    (eq : H.lift s t = H.lift s w) : False := by
  obtain ⟨T,hT,h⟩ := B.cover (H.lift s t)
  have ht' := ((H.spec hs ht).2.1 T hT).mp h
  have hw' := ((H.spec hs hw).2.1 T hT).mp (eq ▸ h)
  have he := (H.spec hs ht).1
  rw [eq,(H.spec hs hw).1] at he
  have same := smul_right_injective ℂ hs.1.ne' (add_left_cancel he)
  have hp := direction_order H.a H.b t w H.turn lt
    ((mul_le_mul_of_nonneg_left (sub_le_sub hw'.2 ht'.1) H.turn.le).trans_lt (H.small T hT))
  rw [same] at hp
  unfold wedge at hp
  linarith

theorem center (t : ℝ) : H.lift 0 t = x := by simp [lift]

def chart : B.FanChart I x F G where
  r := H.r
  pos := H.pos
  u := direction H.a H.b
  unit t _ := unit_direction _ _ _
  f := H.lift
  center t _ := H.center t
  dev s hs t ht := by
    rcases hs.1.eq_or_lt with rfl|hs'
    · rw [H.center,zero_smul,add_zero]
    · exact (H.spec ⟨hs',hs.2⟩ ht).1
  ray t ht := by
    obtain ⟨T,hT,h⟩ := B.cover (H.lift H.r t)
    have h' := ((H.spec ⟨H.pos,le_rfl⟩ ht).2.1 T hT).mp h
    refine ⟨T,hT,?_⟩
    intro s hs
    rcases hs.1.eq_or_lt with rfl|hs'
    · rw [H.center]
      exact H.origin T hT (h'.1.trans h'.2)
    · exact ((H.spec ⟨hs',hs.2⟩ ht).2.1 T hT).mpr h'
  cont := by
    have hh : direction H.a H.b = fun t =>
        (Real.cos (H.a + H.b*t) : ℂ) + (Real.sin (H.a + H.b*t) : ℂ) * Complex.I := by
      funext t
      exact (Complex.re_add_im (direction H.a H.b t)).symm
    rw [hh]
    fun_prop
  closed s hs T hT := by
    have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ H.lift s t ∈ T} =
        Icc 0 1 ∩ Icc (H.lo T) (H.hi T) := by
      ext t
      exact and_congr_right fun ht => (H.spec hs ht).2.1 T hT
    rw [he]
    exact isClosed_Icc.inter isClosed_Icc
  simple s hs := by
    intro t ht w hw he
    rcases lt_trichotomy t w with h|h|h
    · exact (H.distinct hs ht hw h he).elim
    · exact h
    · exact (H.distinct hs hw ht h he.symm).elim
  first s hs := (H.spec hs ⟨le_rfl,zero_le_one⟩).2.2.1 rfl
  last s hs := (H.spec hs ⟨zero_le_one,le_rfl⟩).2.2.2.1 rfl
  inward s hs t ht := (H.spec hs (Ioo_subset_Icc_self ht)).2.2.2.2 ht
  orientation t _ := (local_direction H.a H.b t H.turn).mono fun _ hw _ => hw
  covers := by
    refine ⟨H.r,H.pos,?_⟩
    rintro y ⟨T,hT,hx,hy⟩ hd hi
    obtain ⟨s,hs,t,ht,h,he⟩ := H.cover T hT hx y hy hi hd
    have hh := H.spec hs (Ioo_subset_Icc_self ht)
    exact ⟨s,hs,t,ht,B.injective T hT ((hh.2.1 T hT).mpr h) hy (hh.1.trans he.symm)⟩

end Sectors
end GilbertPollak.Plane.Sheets

#print axioms GilbertPollak.Plane.Sheets.Sectors.chart


namespace GilbertPollak.Plane
open Rows Atlas Finset
open scoped Classical Topology

def Sheets.chord {D : Type} {B : Sheets D} {x y : D} (h : B.Near x y) : B.Edge x y :=
  Classical.choice (Sheets.edge_of_near h)

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Plans
variable (G : Plans R S)

/-- Sufficient local tests on the prescribed triangles. No topology,
continuous inverse, or parametrization of a link is input. -/
structure StarData where
  inside : G.Point → Prop
  interior : ∀ x, inside x → ∃ C : G.sheets.Tiling x Set.univ,
    ∀ T ∈ G.sheets.tiles, x ∈ T → ∀ y ∈ T, dist (G.sheets.p y) (G.sheets.p x) < C.r → inside y
  meet : ∀ i j x, G.gap i x → G.gap j x → i = j ∨ R.E i j ∨ R.E j i
  contact : ∀ i j x, R.E i j → G.gap i x → G.gap j x →
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ G.sheets.p x = c + t • ray c d) ∧
      (inside x → G.sheets.Supported x {y |
        (G.gap i y → wedge (ray c d) (G.sheets.p y - c) ≤ 0) ∧
        (G.gap j y → 0 ≤ wedge (ray c d) (G.sheets.p y - c))})
  M : Finset G.Point
  boundary : ∀ i ∈ M, ¬ inside i
  terminal : ∀ i ∈ M, G.sheets.p i ∈ insert a P
  original : ℕ → ↥M
  sites : ∀ i ≤ R.n, G.sheets.p (original i) = R.p i
  start : ↥M ≃ ↥M
  stop : ↥M ≃ ↥M
  adj : ∀ w, G.sheets.Near (start w) (stop w)
  out : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → ¬ inside z
  half : ∀ w z, z ∈ (Sheets.chord (adj w)).pts →
    ∃ (N : ℂ →L[ℝ] ℝ) (_ : N ≠ 0) (C : G.sheets.Tiling z {v | 0 ≤ N v}),
      ∀ T ∈ G.sheets.tiles, z ∈ T → ∀ y ∈ T, dist (G.sheets.p y) (G.sheets.p z) < C.r →
        (inside y ↔ 0 < N (G.sheets.p y - G.sheets.p z)) ∧
        (inside y → 0 < wedge (G.sheets.p (stop w) - G.sheets.p (start w)) (G.sheets.p y - G.sheets.p (start w)))
  unmarked : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → z ∉ M
  outer : ∀ z, ¬ inside z → z ∉ M → ∃ w, z ∈ (Sheets.chord (adj w)).pts
  label : ↥M → ℕ
  unique : ∀ w z, z ∈ (Sheets.chord (adj w)).pts → ∀ i, G.gap i z → i = label w
  walk : ∀ i ≤ R.n, @Walk _ _ start stop (fun a b => Classical.propDecidable (a = b)) (original i)
    (original (Network.nextMark R.n i)) (univ.filter fun w => i = label w)
  sectors : ∀ m : ↥M, G.sheets.Sectors inside m
    (Sheets.chord (adj (start.symm m))).pts (Sheets.chord (adj (stop.symm m))).pts
  stack : ∀ i ≤ R.n, G.sheets.Stack inside {x | G.gap i x.val}
  shared : ∀ i j, R.E i j → G.sheets.Interval (I := inside) {x | G.gap i x.val ∧ G.gap j x.val}
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    ∃ x, inside x ∧ G.gap k x ∧ G.gap i x ∧ G.gap j x

variable {G}

def StarData.geometry (H : G.StarData) : G.Geometry where
  inside := H.inside
  charts x hx := by
    obtain ⟨C,h⟩ := H.interior x hx
    refine ⟨C.window,?_⟩
    intro z hz
    obtain ⟨⟨T,ht,hx,hy⟩,he⟩ := C.spec z ⟨hz,Set.mem_univ _⟩
    refine h T ht hx (C.lift z) hy ?_
    rw [he,dist_eq_norm,add_sub_cancel_left]
    exact (dist_zero_right z) ▸ (show dist z 0 < C.r from hz)
  meet := H.meet
  contact := H.contact
  M := H.M
  boundary := H.boundary
  terminal := H.terminal
  original := H.original
  sites := H.sites
  start := H.start
  stop := H.stop
  side w := Sheets.chord (H.adj w)
  out := H.out
  collar w z hz := by
    obtain ⟨N,hn,C,h⟩ := H.half w z hz
    refine ⟨N,hn,C.window,?_⟩
    intro v hv
    obtain ⟨⟨T,ht,hz,hy⟩,he⟩ := C.spec v hv
    have hd : dist (G.sheets.p (C.lift v)) (G.sheets.p z) < C.r := by
      rw [he,dist_eq_norm,add_sub_cancel_left]
      exact (dist_zero_right v) ▸ (show dist v 0 < C.r from hv.1)
    obtain ⟨hi,hw⟩ := h T ht hz _ hy hd
    rw [he,add_sub_cancel_left] at hi
    exact ⟨hi,fun hh => hw (hi.mpr hh)⟩
  unmarked := H.unmarked
  outer := H.outer
  label := H.label
  unique := H.unique
  walk := H.walk
  polar m := (H.sectors m).chart
  stack := H.stack
  shared := H.shared
  fork := H.fork

end Plans

/-- An alternative sufficient hypothesis. The final proof constructs
PastingLemma directly in Inequality.lean and does not require StarLemma. -/
def StarLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S →
    Nonempty (Plans R S) → ∃ G : Plans R S, Nonempty G.StarData

theorem StarLemma.pasting (h : StarLemma) : PastingLemma := by
  intro a b P l R S ha hm emb plans
  obtain ⟨G,⟨H⟩⟩ := h a b P l R S ha hm emb plans
  exact ⟨G,⟨H.geometry⟩⟩

theorem gilbert_pollak_of_stars (stars : StarLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_pasting stars.pasting

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.StarData.geometry
#print axioms GilbertPollak.Plane.gilbert_pollak_of_stars
