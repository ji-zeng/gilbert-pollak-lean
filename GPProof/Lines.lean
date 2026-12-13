module

public import GPProof.Reciprocal

/-!
# Physical lines and triangle data
-/

@[expose] public section

/-! ## PhysicalLines -/
section
/-!
Physical line sweeps on a compact flat disk, conditional on geometric data.
The metric on the disk is intrinsic. Each of the two directions uses its
own orthogonal coordinates (axis, transverse) in the development.

A geometric chord has endpoints on the boundary and straight unit-speed
development. Local sector data give a finite partition by closed gaps.
Continuity and local midpoint convexity give the secant inequalities.
We derive ordered labels, support inequalities and local persistence,
then construct a sweep along the given physical paths.
-/
set_option autoImplicit false

namespace GilbertPollak.Rows
noncomputable section

variable {D V : Type*} [MetricSpace D] {E : Edges} {X : ℕ → ℤ}

/-- A flat coordinate chart on a ball. The development need not be
one-to-one outside each such chart. -/
def FlatBall (inside : D → Prop) (axis transverse : D → ℝ) (o : D) (r : ℝ) : Prop :=
  (∀ p, dist p o < r → inside p) ∧
  ∀ p q, dist p o < r → dist q o < r →
    dist p q ^ 2 = (axis p - axis q)^2 + (transverse p - transverse q)^2

/-- All chords in one fixed direction. There is no continuity hypothesis
on either endpoint, or on the dependence of a chord on its base point. -/
structure Chords (D : Type*) [MetricSpace D] where
  inside : D → Prop
  axis : D → ℝ
  transverse : D → ℝ
  charts : ∀ o, inside o → ∃ r > 0, FlatBall inside axis transverse o r
  lo : D → ℝ
  hi : D → ℝ
  move : D → ℝ → D
  origin : ∀ x, inside x → move x 0 = x
  bounds : ∀ x, inside x → lo x < 0 ∧ 0 < hi x
  interior : ∀ x, inside x → ∀ t, lo x < t → t < hi x → inside (move x t)
  ends : ∀ x, inside x → ¬ inside (move x (lo x)) ∧ ¬ inside (move x (hi x))
  straight : ∀ x, inside x → ∀ t, lo x ≤ t → t ≤ hi x →
    axis (move x t) = axis x + t ∧ transverse (move x t) = transverse x
  length : ∀ x, inside x → ∀ s t, lo x ≤ s → s ≤ hi x → lo x ≤ t → t ≤ hi x →
    dist (move x s) (move x t) ≤ |s-t|

namespace Chords

variable (C : Chords D)

/-- The translated interior segment still exists and ends near the
original endpoint. Distances are measured on the disk, even at overlaps. -/
def Reaches (x : D) (t : ℝ) : Prop :=
  ∃ δ > 0, ∀ y, C.inside y → dist y x < δ →
    C.lo y < t ∧ t < C.hi y ∧ dist (C.move y t) (C.move x t) ≤ dist y x

private theorem short_step {x o : D} {s t r : ℝ} (hx : C.inside x)
    (chart : FlatBall C.inside C.axis C.transverse o r)
    (hs : C.lo x < s ∧ s < C.hi x) (ht : C.lo x < t ∧ t < C.hi x)
    (hsx : dist (C.move x s) o < r/4) (htx : dist (C.move x t) o < r/4)
    (hst : |t-s| < r/4) (h : C.Reaches x s) : C.Reaches x t := by
  obtain ⟨δ, hδ, hnear⟩ := h
  have hr : 0 < r/4 := lt_of_le_of_lt (abs_nonneg _) hst
  refine ⟨min δ (r/4), lt_min hδ hr, ?_⟩
  intro y hy hd
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd
  obtain ⟨hy₁, hy₂, hys⟩ := hnear y hy hd₁
  have hyo : dist (C.move y s) o < r/2 := by
    linarith [dist_triangle (C.move y s) (C.move x s) o]
  have close (u : ℝ) (hul : C.lo y ≤ u) (hur : u ≤ C.hi y) (hu : |u-s| < r/4) :
      dist (C.move y u) o < r := by
    have := C.length y hy u s hul hur hy₁.le hy₂.le
    linarith [dist_triangle (C.move y u) (C.move y s) o]
  -- A first boundary hit between s and t would be interior to the chart.
  have hyl : C.lo y < t := by
    by_contra! hle
    apply (C.ends y hy).1
    apply chart.1
    apply close _ le_rfl (hy₁.trans hy₂).le
    rw [abs_lt] at hst ⊢
    constructor <;> linarith
  have hyr : t < C.hi y := by
    by_contra! hge
    apply (C.ends y hy).2
    apply chart.1
    apply close _ (hy₁.trans hy₂).le le_rfl
    rw [abs_lt] at hst ⊢
    constructor <;> linarith
  refine ⟨hyl, hyr, le_trans ?_ hys⟩
  apply le_of_sq_le_sq _ dist_nonneg
  rw [chart.2 _ _ (close t hyl.le hyr.le hst) (by linarith : dist (C.move x t) o < r),
    chart.2 _ _ (by linarith : dist (C.move y s) o < r)
      (by linarith : dist (C.move x s) o < r)]
  obtain ⟨a, b⟩ := C.straight x hx s hs.1.le hs.2.le
  obtain ⟨c, d⟩ := C.straight x hx t ht.1.le ht.2.le
  obtain ⟨e, f⟩ := C.straight y hy s hy₁.le hy₂.le
  obtain ⟨g, k⟩ := C.straight y hy t hyl.le hyr.le
  rw [a, b, c, d, e, f, g, k, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Propagate through a connected interval using only local metric charts.
An arbitrarily singular change of the first boundary hit causes no problem. -/
theorem reaches {x : D} (hx : C.inside x) {t : ℝ}
    (hl : C.lo x < t) (hr : t < C.hi x) : C.Reaches x t := by
  have h₀ : C.Reaches x 0 := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro y hy _
    refine ⟨(C.bounds y hy).1, (C.bounds y hy).2, ?_⟩
    rw [C.origin y hy, C.origin x hx]
  have hp : IsPreconnected (Set.Ioo (C.lo x) (C.hi x)) := isPreconnected_Ioo
  have H : C.Reaches x 0 ↔ C.Reaches x t := by
    refine hp.induction₂ (fun u v => C.Reaches x u ↔ C.Reaches x v) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
      (C.bounds x hx) ⟨hl, hr⟩
    intro u hu
    obtain ⟨r, hr₀, chart⟩ := C.charts _ (C.interior _ hx u hu.1 hu.2)
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r/4, by linarith, ?_⟩
    intro v hv
    have hvu : |v-u| < r/4 := by
      rw [← Real.dist_eq]
      exact hv.1
    have h₁ : dist (C.move x u) (C.move x u) < r/4 := by rw [dist_self]; linarith
    have h₂ : dist (C.move x v) (C.move x u) < r/4 :=
      lt_of_le_of_lt (C.length _ hx v u hv.2.1.le hv.2.2.le hu.1.le hu.2.le) hvu
    exact ⟨C.short_step hx chart hu hv.2 h₁ h₂ hvu,
      C.short_step hx chart hv.2 hu h₂ h₁ (by rwa [abs_sub_comm])⟩
  exact H.mp h₀

end Chords

/-- Secant form of convexity on an interval, without division. -/
def ChordConvex (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ p q r, a ≤ p → p < q → q < r → r ≤ b →
    (f q - f p) * (r-q) ≤ (f r - f q) * (q-p)

/-- Local midpoint convexity on flat charts. Straight chords need no
globally injective projection. -/
def Chords.LocallyConvex (C : Chords D) (u : D → ℝ) : Prop :=
  Continuous u ∧ ∀ x, C.inside x → ∃ d > 0, ∀ y z,
    dist y x < d → dist z x < d →
    C.axis y + C.axis z = 2 * C.axis x →
    C.transverse y + C.transverse z = 2 * C.transverse x →
    2 * u x ≤ u y + u z

/-- A positive deviation above a secant would give an interior
maximum after adding a small strictly convex quadratic. The scaling
here avoids division by a chord length. -/
theorem ChordConvex.of_local_midpoints {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b))
    (hm : ∀ t, a < t → t < b → ∃ d > 0, ∀ e, 0 < e → e < d →
      a ≤ t-e → t+e ≤ b → 2 * f t ≤ f (t-e) + f (t+e)) :
    ChordConvex f a b := by
  intro p q r hp hpq hqr hr
  by_contra! hbad
  let W := fun z => (f z - f p) * (r-p) - (f r - f p) * (z-p)
  let k := (q-p) * (r-q) + 1
  let w := W q
  have hw : 0 < w := by dsimp [w, W]; linarith
  have hk : 0 < k := add_pos (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)) zero_lt_one
  let test := fun z => k * W z + w * ((z-p) * (z-r))
  have hs : ContinuousOn f (Set.Icc p r) :=
    hc.mono (fun _ hz => ⟨hp.trans hz.1, hz.2.trans hr⟩)
  have hcW : ContinuousOn W (Set.Icc p r) :=
    ((hs.sub continuousOn_const).mul continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hct : ContinuousOn test (Set.Icc p r) :=
    (continuousOn_const.mul hcW).add (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)))
  have hq : test q = w := by dsimp [test, k, w]; ring
  have hqmem : q ∈ Set.Icc p r := ⟨hpq.le, hqr.le⟩
  obtain ⟨t, ht, hm₁⟩ := isCompact_Icc.exists_isMaxOn ⟨q, hqmem⟩ hct
  have hpos : 0 < test t := lt_of_lt_of_le (hq.symm ▸ hw : 0 < test q) (hm₁ hqmem)
  have htl : p < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    have hz : test p = 0 := by dsimp [test, W]; ring
    exact hpos.ne hz.symm
  have htr : t < r := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro h
    have hz : test r = 0 := by dsimp [test, W]; ring
    rw [h, hz] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨d, hd, hmid⟩ := hm t (hp.trans_lt htl) (htr.trans_le hr)
  let e := min (d/2) (min (t-p) (r-t))
  have he : 0 < e := lt_min (by linarith) (lt_min (sub_pos.mpr htl) (sub_pos.mpr htr))
  have hed : e < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hel : e ≤ t-p := le_trans (min_le_right _ _) (min_le_left _ _)
  have her : e ≤ r-t := le_trans (min_le_right _ _) (min_le_right _ _)
  have hleft : t-e ∈ Set.Icc p r := ⟨by linarith, by linarith⟩
  have hright : t+e ∈ Set.Icc p r := ⟨by linarith, by linarith⟩
  have hF := hmid e he hed (hp.trans hleft.1) (hright.2.trans hr)
  have hmul := mul_le_mul_of_nonneg_left hF
    (mul_pos hk (sub_pos.mpr (hpq.trans hqr))).le
  have hsum : test (t-e) + test (t+e) ≤ 2 * test t := by
    rw [two_mul]
    exact add_le_add (hm₁ hleft) (hm₁ hright)
  dsimp only [test, W] at hsum
  linarith only [hsum, hmul, mul_pos hw (mul_pos he he)]

/-- Chordwise convexity follows from continuity at the boundary and
local midpoint convexity in the open disk. -/
theorem Chords.LocallyConvex.restrict {C : Chords D} {u : D → ℝ}
    (h : C.LocallyConvex u) {x : D} (hx : C.inside x) :
    ChordConvex (u ∘ C.move x) (C.lo x) (C.hi x) := by
  have hc : ContinuousOn (C.move x) (Set.Icc (C.lo x) (C.hi x)) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro v hv hdist
    rw [Real.dist_eq] at hdist
    exact (C.length _ hx v t hv.1 hv.2 ht.1 ht.2).trans_lt hdist
  apply ChordConvex.of_local_midpoints (h.1.comp_continuousOn hc)
  intro t hl hr
  obtain ⟨d, hd, hmid⟩ := h.2 _ (C.interior _ hx t hl hr)
  refine ⟨d, hd, ?_⟩
  intro e he he' h₁ h₂
  have h₃ : t-e ≤ C.hi x := by linarith
  have h₄ : C.lo x ≤ t+e := by linarith
  have hleft := C.length _ hx (t-e) t h₁ h₃ hl.le hr.le
  have hright := C.length _ hx (t+e) t h₄ h₂ hl.le hr.le
  rw [show t-e-t = -e by ring, abs_neg, abs_of_pos he] at hleft
  rw [show t+e-t = e by ring, abs_of_pos he] at hright
  obtain ⟨ha, hb⟩ := C.straight _ hx t hl.le hr.le
  obtain ⟨hc, hd⟩ := C.straight _ hx (t-e) h₁ h₃
  obtain ⟨hf, hg⟩ := C.straight _ hx (t+e) h₄ h₂
  apply hmid _ _ (hleft.trans_lt he') (hright.trans_lt he')
  · rw [ha, hc, hf]; ring
  · rw [hb, hd, hg]; ring

/-- A positive length closed interval where the indicated slope occurs. -/
def AffinePiece (f : ℝ → ℝ) (s p q : ℝ) : Prop :=
  p < q ∧ ∀ t, p ≤ t → t ≤ q → f t = f p + s * (t-p)

theorem ChordConvex.lower {f : ℝ → ℝ} {a b s p q : ℝ}
    (h : ChordConvex f a b) (haf : AffinePiece f s p q)
    (hp : a ≤ p) (hq : q ≤ b) {x : ℝ} (hl : a ≤ x) (hr : x ≤ b) :
    f p + s * (x-p) ≤ f x := by
  obtain ⟨hpq, aff⟩ := haf
  have he := aff q hpq.le le_rfl
  rcases lt_or_ge x p with hxp | hpx
  · have hw := h x p q hl hxp hpq hq
    rw [he] at hw
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hpq)
    linarith
  rcases le_or_gt x q with hxq | hqx
  · exact (aff x hpx hxq).symm.le
  · have hw := h p q x hp hpq hqx hr
    rw [he] at hw
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hpq)
    linarith

/-- On a crease, either incident face can supply its slope via a
one-sided affine piece. -/
def SlopeAtZero (f : ℝ → ℝ) (a b s : ℝ) : Prop :=
  ∃ p q, a ≤ p ∧ p ≤ 0 ∧ 0 ≤ q ∧ q ≤ b ∧ AffinePiece f s p q

theorem SlopeAtZero.lower {f : ℝ → ℝ} {a b s : ℝ}
    (h : SlopeAtZero f a b s) (hc : ChordConvex f a b)
    {x : ℝ} (hl : a ≤ x) (hr : x ≤ b) :
    f 0 + s*x ≤ f x := by
  obtain ⟨p, q, hp, hp₀, hq₀, hq, ha⟩ := h
  have h₀ := ha.2 0 hp₀ hq₀
  linarith [hc.lower ha hp hq hl hr]

/-- Local sector condition along each line. At a junction the two
half-segments may receive different labels. At a boundary point the
condition on the absent side is vacuous apart from the point itself. -/
def LocalSectors (G : ℕ → ℝ → Prop) (a b : ℝ) : Prop :=
  ∀ t, a ≤ t → t ≤ b → ∃ d > 0, ∃ i j,
    (∀ u, a ≤ u → t-d < u → u ≤ t → G i u) ∧
    (∀ u, u ≤ b → t ≤ u → u < t+d → G j u)

/-- A finite labelled partition. Count zero is allowed for the
degenerate interval used to start the construction. -/
structure ChordPartition (G : ℕ → ℝ → Prop) (a b : ℝ) where
  count : ℕ
  cut : ℕ → ℝ
  cell : ℕ → ℕ
  first : cut 0 = a
  final : cut count = b
  step : ∀ i < count, cut i < cut (i+1) ∧ ∀ t, cut i ≤ t → t ≤ cut (i+1) → G (cell i) t

namespace ChordPartition

variable {G : ℕ → ℝ → Prop} {a b : ℝ}

private def empty (G : ℕ → ℝ → Prop) (a : ℝ) : ChordPartition G a a where
  count := 0
  cut := fun _ => a
  cell := fun _ => 0
  first := rfl
  final := rfl
  step := by intro i hi; omega

private def append (L : ChordPartition G a b) {c : ℝ} (h : b < c)
    (j : ℕ) (hg : ∀ t, b ≤ t → t ≤ c → G j t) : ChordPartition G a c where
  count := L.count + 1
  cut := fun i => if i ≤ L.count then L.cut i else c
  cell := fun i => if i < L.count then L.cell i else j
  first := by simp [L.first]
  final := by simp
  step := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · have h' : i+1 ≤ L.count := hi
      simpa only [hi, hi.le, h', ↓reduceIte] using L.step i hi
    · simpa [L.final] using And.intro h hg

/-- Left sectors close the set of reachable endpoints at its supremum.
Right sectors extend the partition unless the boundary is reached. -/
theorem exists_of_local (hab : a ≤ b) (hs : LocalSectors G a b) :
    Nonempty (ChordPartition G a b) := by
  let S := {t : ℝ | a ≤ t ∧ t ≤ b ∧ Nonempty (ChordPartition G a t)}
  have h₀ : a ∈ S := ⟨le_rfl, hab, ⟨empty G a⟩⟩
  have hn : S.Nonempty := ⟨a, h₀⟩
  have hb : ∀ t ∈ S, t ≤ b := fun _ ht => ht.2.1
  have bd : BddAbove S := ⟨b, hb⟩
  have hl := le_csSup bd h₀
  have hr := csSup_le hn hb
  obtain ⟨d, hd, i, j, hleft, hright⟩ := hs (sSup S) hl hr
  obtain ⟨u, hu, hlu⟩ := exists_lt_of_lt_csSup hn (show sSup S - d < sSup S by linarith)
  have hur := le_csSup bd hu
  obtain ⟨L⟩ := hu.2.2
  have hsup : Nonempty (ChordPartition G a (sSup S)) := by
    rcases lt_or_eq_of_le hur with h | he
    · exact ⟨L.append h i (fun t ht ht' =>
        hleft t (hu.1.trans ht) (hlu.trans_le ht) ht')⟩
    · rw [← he]; exact ⟨L⟩
  rcases lt_or_eq_of_le hr with h | he
  · obtain ⟨A⟩ := hsup
    let u' := min b (sSup S + d/2)
    have h₁ : sSup S < u' := lt_min h (by linarith)
    have h₂ : u' ≤ b := min_le_left _ _
    have h₃ : u' < sSup S + d :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hm : u' ∈ S := ⟨hl.trans h₁.le, h₂, ⟨A.append h₁ j (fun t ht ht' =>
      hright t (ht'.trans h₂) ht (ht'.trans_lt h₃))⟩⟩
    exact False.elim (h₁.not_ge (le_csSup bd hm))
  · rwa [he] at hsup

end ChordPartition

/-- Closed gaps, their initial affine heights, a raised function, and
local sectors along the physical chords. The index X i is the directional
slope of the initial function in gap i. -/
structure PhysicalLines (D : Type*) [MetricSpace D] (E : Edges) (X : ℕ → ℤ)
    extends Chords D where
  gap : ℕ → D → Prop
  bound : ℕ
  finite : ∀ i x, gap i x → i < bound
  closed : ∀ i, IsClosed {x | gap i x}
  meet : ∀ i j x, gap i x → gap j x → i = j ∨ E i j ∨ E j i
  jump : ∀ i j, E i j → |X i - X j| ≤ 1
  old : D → ℝ
  raised : D → ℝ
  affine : ∀ i, ∃ c b : ℝ, ∀ x, gap i x →
    old x = (X i : ℝ) * axis x + c * transverse x + b
  local_old : toChords.LocallyConvex old
  local_raised : toChords.LocallyConvex raised
  grow : ∀ x, inside x → old x ≤ raised x
  fixed : ∀ x, ¬ inside x → raised x = old x
  sectors : ∀ x, inside x → LocalSectors (fun i t => gap i (move x t)) (lo x) (hi x)

namespace PhysicalLines

variable (F : PhysicalLines D E X) {x : D}

theorem convex_old (x : D) (hx : F.inside x) :
    ChordConvex (F.old ∘ F.move x) (F.lo x) (F.hi x) :=
  F.local_old.restrict hx

theorem convex_raised (x : D) (hx : F.inside x) :
    ChordConvex (F.raised ∘ F.move x) (F.lo x) (F.hi x) :=
  F.local_raised.restrict hx

private def partition (x : D) (hx : F.inside x) :
    ChordPartition (fun i t => F.gap i (F.move x t)) (F.lo x) (F.hi x) :=
  Classical.choice (ChordPartition.exists_of_local
    ((F.bounds x hx).1.trans (F.bounds x hx).2).le (F.sectors x hx))

private theorem nonempty (x : D) (hx : F.inside x) : 1 ≤ (F.partition x hx).count := by
  by_contra! h
  have he : (F.partition x hx).count = 0 := by omega
  have hg := (F.partition x hx).final
  rw [he, (F.partition x hx).first] at hg
  exact ((F.bounds _ hx).1.trans (F.bounds _ hx).2).ne hg

def last (x : D) : ℕ := by
  classical
  exact if hx : F.inside x then (F.partition x hx).count - 1 else 0

def cut (x : D) : ℕ → ℝ := by
  classical
  exact if hx : F.inside x then (F.partition x hx).cut else fun _ => 0

def cell (x : D) : ℕ → ℕ := by
  classical
  exact if hx : F.inside x then (F.partition x hx).cell else fun _ => 0

private theorem first_cut (x : D) (hx : F.inside x) : F.cut x 0 = F.lo x := by
  simp only [cut, hx, ↓reduceDIte]
  exact (F.partition x hx).first

private theorem last_cut (x : D) (hx : F.inside x) : F.cut x (F.last x+1) = F.hi x := by
  simp only [cut, last, hx, ↓reduceDIte, Nat.sub_add_cancel (F.nonempty x hx)]
  exact (F.partition x hx).final

private theorem partition_step (x : D) (hx : F.inside x) (i : ℕ) (hi : i ≤ F.last x) :
    F.cut x i < F.cut x (i+1) ∧ ∀ t, F.cut x i ≤ t → t ≤ F.cut x (i+1) →
      F.gap (F.cell x i) (F.move x t) := by
  simp only [last, hx, ↓reduceDIte] at hi
  simp only [cut, cell, hx, ↓reduceDIte]
  have := F.nonempty _ hx
  exact (F.partition x hx).step i (by omega)

private theorem strict (x : D) (hx : F.inside x) (i : ℕ) (hi : i ≤ F.last x) :
    F.cut x i < F.cut x (i+1) := (F.partition_step x hx i hi).1

private theorem covers (x : D) (hx : F.inside x) (i : ℕ) (hi : i ≤ F.last x) :
    ∀ t, F.cut x i ≤ t → t ≤ F.cut x (i+1) → F.gap (F.cell x i) (F.move x t) :=
  (F.partition_step x hx i hi).2

/-- The indicated slope occurs on a nontrivial subinterval of the
raised chord height containing the base point, possibly at one end. -/
def slope (x : D) (s : ℝ) : Prop :=
  SlopeAtZero (F.raised ∘ F.move x) (F.lo x) (F.hi x) s

private theorem cut_bounds (hx : F.inside x) (i : ℕ) (hi : i ≤ F.last x) :
    F.lo x ≤ F.cut x i ∧ F.cut x (i+1) ≤ F.hi x := by
  have cmp (a b : ℕ) (hab : a ≤ b) (hb : b ≤ F.last x + 1) : F.cut x a ≤ F.cut x b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (F.strict _ hx b (by omega)).le
  rw [← F.first_cut x hx, ← F.last_cut x hx]
  exact ⟨cmp _ _ (by omega) (by omega), cmp _ _ (by omega) (by omega)⟩

private theorem old_difference (hx : F.inside x) {i : ℕ} {u v : ℝ}
    (hu : F.lo x ≤ u) (hu' : u ≤ F.hi x) (hv : F.lo x ≤ v) (hv' : v ≤ F.hi x)
    (hu₀ : F.gap i (F.move x u)) (hv₀ : F.gap i (F.move x v)) :
    F.old (F.move x v) = F.old (F.move x u) + (X i : ℝ) * (v-u) := by
  obtain ⟨c, b, h⟩ := F.affine i
  obtain ⟨h₁, h₂⟩ := F.straight _ hx u hu hu'
  obtain ⟨h₃, h₄⟩ := F.straight _ hx v hv hv'
  rw [h _ hu₀, h _ hv₀, h₁, h₂, h₃, h₄]
  ring

private theorem piece (hx : F.inside x) (i : ℕ) (hi : i ≤ F.last x) :
    AffinePiece (F.old ∘ F.move x) (X (F.cell x i) : ℝ) (F.cut x i) (F.cut x (i+1)) := by
  have hb := F.cut_bounds hx i hi
  refine ⟨F.strict _ hx i hi, ?_⟩
  intro t hl hr
  exact F.old_difference hx hb.1 (hl.trans (hr.trans hb.2)) (hb.1.trans hl) (hr.trans hb.2)
    (F.covers _ hx i hi _ le_rfl (hl.trans hr)) (F.covers _ hx i hi _ hl hr)

private theorem consecutive (hx : F.inside x) (i : ℕ) (hi : i < F.last x) :
    F.cell x i = F.cell x (i+1) ∨ E (F.cell x i) (F.cell x (i+1)) ∨
    E (F.cell x (i+1)) (F.cell x i) := by
  exact F.meet _ _ (F.move x (F.cut x (i+1)))
    (F.covers _ hx i hi.le _ (F.strict _ hx i hi.le).le le_rfl)
    (F.covers _ hx (i+1) hi _ le_rfl (F.strict _ hx (i+1) hi).le)

private theorem ordered_step (hx : F.inside x) (i : ℕ) (hi : i < F.last x) :
    X (F.cell x i) ≤ X (F.cell x (i+1)) := by
  obtain ⟨h, a⟩ := F.piece hx i hi.le
  obtain ⟨j, b⟩ := F.piece hx (i+1) hi
  have q := (F.convex_old _ hx) _ _ _ (F.cut_bounds hx i hi.le).1 h j
    (F.cut_bounds hx (i+1) hi).2
  rw [b _ j.le le_rfl, a _ h.le le_rfl] at q
  have hh : (X (F.cell x i) : ℝ) ≤ (X (F.cell x (i+1)) : ℝ) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr j)
    linarith
  exact_mod_cast hh

/-- Derive adjacency, ordered slopes and the unit step bound. -/
def trace (hx : F.inside x) : Trace E X where
  n := F.last x
  cell := F.cell x
  adjacent := F.consecutive hx
  ordered := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (F.ordered_step hx j hj)
  small := by
    intro i hi
    rcases F.consecutive hx i hi with he | he | he
    · rw [he]; omega
    · obtain ⟨h₁, h₂⟩ := abs_le.mp (F.jump _ _ he)
      omega
    · obtain ⟨h₁, h₂⟩ := abs_le.mp (F.jump _ _ he)
      omega

/-- Compare the two convex heights at the base point and the two
physical endpoints. The four support inequalities are conclusions. -/
theorem supports (hx : F.inside x) {s : ℝ} (hs : F.slope x s) :
    (F.trace hx).supports s := by
  obtain ⟨hl, hr⟩ := F.bounds _ hx
  have h := F.convex_old _ hx
  have hu := F.convex_raised _ hx
  have h₀ := F.cut_bounds hx 0 (Nat.zero_le _)
  have hn := F.cut_bounds hx (F.last x) le_rfl
  have ha := F.piece hx 0 (Nat.zero_le _)
  have hb := F.piece hx (F.last x) le_rfl
  have p := h.lower ha h₀.1 h₀.2 hl.le hr.le
  have q := h.lower hb hn.1 hn.2 hl.le hr.le
  have q' := hb.2 _ hb.1.le le_rfl
  have r := SlopeAtZero.lower hs hu le_rfl (hl.trans hr).le
  have t := SlopeAtZero.lower hs hu (hl.trans hr).le le_rfl
  simp only [Function.comp_apply, F.first_cut _ hx, F.last_cut _ hx, F.origin _ hx,
    F.fixed _ (F.ends _ hx).1, F.fixed _ (F.ends _ hx).2] at p q q' r t
  refine ⟨-F.lo x, F.hi x, F.old (F.move x (F.lo x)), F.old (F.move x (F.hi x)),
    F.old x, F.raised x, neg_pos.mpr hl, hr, F.grow _ hx, ?_, ?_, ?_, ?_⟩
  · change _ + (X (F.cell x 0) : ℝ) * _ ≤ _
    linarith
  · change _ - (X (F.cell x (F.last x)) : ℝ) * _ ≤ _
    linarith
  · linarith
  · exact t

/-- A finite family of predicates, each true at most once, can be
avoided in any open interval of positive length. -/
private theorem avoid_points (bad : ℕ → ℝ → Prop)
    (rare : ∀ i u v, bad i u → bad i v → u = v)
    (n : ℕ) (p q : ℝ) (hpq : p < q) :
    ∃ t, p < t ∧ t < q ∧ ∀ i < n, ¬ bad i t := by
  induction n generalizing p q with
  | zero => exact ⟨(p+q)/2, by linarith, by linarith, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨u, hlu, hru, hu⟩ := ih p ((p+q)/2) (by linarith)
    obtain ⟨v, hlv, hrv, hv⟩ := ih ((p+q)/2) q (by linarith)
    by_cases h : bad n u
    · refine ⟨v, by linarith, hrv, ?_⟩
      intro i hi hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hv i hi hb
      · linarith [rare _ _ _ h hb]
    · refine ⟨u, hlu, by linarith, ?_⟩
      intro i hi hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hu i hi hb
      · exact h hb

/-- An open piece contains a point where every incident gap has the
same index. A gap of a different slope can intersect the piece only
once. This also handles a whole piece lying along a tree edge. -/
theorem witness (hx : F.inside x) (v : ℕ) (hm : (F.trace hx).meets v) :
    ∃ t, F.lo x < t ∧ t < F.hi x ∧ F.gap v (F.move x t) ∧
      ∀ w, F.gap w (F.move x t) → X w = X v := by
  obtain ⟨i, hi, hcell⟩ := hm
  change i ≤ F.last x at hi
  change F.cell x i = v at hcell
  subst v
  obtain ⟨h₁, h₂⟩ := F.cut_bounds hx i hi
  let bad (w : ℕ) (t : ℝ) := F.cut x i < t ∧ t < F.cut x (i+1) ∧
    F.gap w (F.move x t) ∧ X w ≠ X (F.cell x i)
  have rare (w : ℕ) (u v : ℝ) (hu : bad w u) (hv : bad w v) : u = v := by
    have hu₁ := h₁.trans hu.1.le
    have hu₂ := hu.2.1.le.trans h₂
    have hv₁ := h₁.trans hv.1.le
    have hv₂ := hv.2.1.le.trans h₂
    have h := F.old_difference hx hu₁ hu₂ hv₁ hv₂ hu.2.2.1 hv.2.2.1
    have h' := F.old_difference hx hu₁ hu₂ hv₁ hv₂
      (F.covers x hx i hi u hu.1.le hu.2.1.le) (F.covers x hx i hi v hv.1.le hv.2.1.le)
    have he : ((X w : ℝ) - X (F.cell x i)) * (v-u) = 0 := by linarith
    rcases mul_eq_zero.mp he with he | he
    · have hbad : X w = X (F.cell x i) := by exact_mod_cast sub_eq_zero.mp he
      exact False.elim (hu.2.2.2 hbad)
    · exact (sub_eq_zero.mp he).symm
  obtain ⟨t, hl, hr, ht⟩ := avoid_points bad rare F.bound _ _ (F.strict _ hx i hi)
  refine ⟨t, h₁.trans_lt hl, hr.trans_le h₂, F.covers _ hx i hi t hl.le hr.le, ?_⟩
  intro w hw
  by_contra he
  exact ht w (F.finite w _ hw) ⟨hl, hr, hw, he⟩

/-- A finite collection of closed sets has no new incident labels
sufficiently close to a given point. -/
private theorem nearby (z : D) : ∃ ε > 0, ∀ y, dist y z < ε → ∀ w, F.gap w y → F.gap w z := by
  have H (n : ℕ) : ∃ ε > 0, ∀ y, dist y z < ε → ∀ w < n, F.gap w y → F.gap w z := by
    induction n with
    | zero => exact ⟨1, zero_lt_one, fun _ _ _ h => by omega⟩
    | succ n ih =>
      obtain ⟨a, ha, h⟩ := ih
      have step : ∃ b > 0, ∀ y, dist y z < b → F.gap n y → F.gap n z := by
        by_cases hz : F.gap n z
        · exact ⟨1, zero_lt_one, fun _ _ _ => hz⟩
        obtain ⟨b, hb, h'⟩ := Metric.isOpen_iff.mp (F.closed n).isOpen_compl z hz
        exact ⟨b, hb, fun _ h₀ h₁ => False.elim (h' h₀ h₁)⟩
      obtain ⟨b, hb, h'⟩ := step
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro y hy w hw hwy
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hw) with hw | rfl
      · exact h y h₁ w hw hwy
      · exact h' y h₂ hwy
  obtain ⟨ε, hε, h⟩ := H F.bound
  exact ⟨ε, hε, fun y hy w hw => h y hy w (F.finite w y hw) hw⟩

theorem meets_at (hx : F.inside x) {t : ℝ} (hl : F.lo x ≤ t) (hr : t ≤ F.hi x) :
    ∃ w, (F.trace hx).meets w ∧ F.gap w (F.move x t) := by
  have aux (i : ℕ) (hi : i ≤ F.last x) (hs : t ≤ F.cut x (i+1)) :
      ∃ w, (F.trace hx).meets w ∧ F.gap w (F.move x t) := by
    induction i with
    | zero =>
      rw [← F.first_cut _ hx] at hl
      exact ⟨_, ⟨0, hi, rfl⟩, F.covers x hx 0 hi t hl hs⟩
    | succ i ih =>
      rcases le_total t (F.cut x (i+1)) with ht | ht
      · exact ih (by omega) ht
      · exact ⟨_, ⟨i+1, hi, rfl⟩, F.covers x hx (i+1) hi t ht hs⟩
  exact aux _ le_rfl (by rwa [F.last_cut _ hx])

/-- Translate an interior witness along a continuous path of base
points. The new label may lie on the opposite bank of a parallel edge. -/
theorem stable {c : ℝ → D} (hc : Continuous c) (hi : ∀ t, F.inside (c t)) :
    Stable (fun t => F.trace (hi t)) := by
  intro t v hv
  obtain ⟨u, hl, hr, hg, he⟩ := F.witness (hi t) v hv
  obtain ⟨a, ha, hnear⟩ := F.nearby (F.move (c t) u)
  obtain ⟨b, hb, hreach⟩ := F.toChords.reaches (hi t) hl hr
  obtain ⟨δ, hδ, hpath⟩ := Metric.continuous_iff.mp hc t (min a b) (lt_min ha hb)
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hpath s (by rwa [Real.dist_eq]))
  obtain ⟨h₃, h₄, h₅⟩ := hreach (c s) (hi s) h₂
  obtain ⟨w, hw, hgap⟩ := F.meets_at (hi s) h₃.le h₄.le
  have h := hnear _ (h₅.trans_lt h₁) w hgap
  exact ⟨w, hw, he _ h, F.meet _ _ _ hg h⟩

end PhysicalLines

/-- Exterior nodes use a synthetic single gap. Changing a schedule at
one instant to a subset of its labels preserves the one-sided notion
of stability. No limiting assertion about unwanted labels is required. -/
private theorem stable_replace {p : ℝ → Trace E X} (hp : Stable p) (a : ℝ)
    (L : Trace E X) (hL : ∀ v, L.meets v → (p a).meets v) :
    Stable (fun t => if t = a then L else p t) := by
  intro t v hv
  by_cases h : t = a
  · subst t
    simp only [↓reduceIte] at hv
    obtain ⟨d, hd, H⟩ := hp a v (hL v hv)
    refine ⟨d, hd, ?_⟩
    intro s hs
    by_cases hsa : s = a
    · simp only [hsa, ↓reduceIte]
      exact ⟨v, hv, rfl, Or.inl rfl⟩
    · simp only [hsa, ↓reduceIte]
      exact H s hs
  · simp only [h, ↓reduceIte] at hv
    obtain ⟨d, hd, H⟩ := hp t v hv
    refine ⟨min d |a-t|, lt_min hd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))), ?_⟩
    intro s hs
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hs
    have hsa : s ≠ a := by rintro rfl; exact lt_irrefl _ h₂
    simp only [hsa, ↓reduceIte]
    exact H s h₁

private def singletonTrace (E : Edges) (X : ℕ → ℤ) (i : ℕ) : Trace E X where
  n := 0
  cell := fun _ => i
  adjacent := fun _ _ => Or.inl rfl
  ordered := fun _ _ _ _ => le_rfl
  small := by intro _ _; omega

private theorem singleton_supports (i : ℕ) :
    (singletonTrace E X i).supports (X i : ℝ) := by
  refine ⟨1, 1, -(X i : ℝ), (X i : ℝ), 0, 0, zero_lt_one, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp [singletonTrace]

private theorem smaller_slope {f : ℝ → ℝ} {a b s t δ : ℝ}
    (hc : ChordConvex f a b) (ha : a ≤ 0) (hd : 0 < δ) (hb : δ ≤ b)
    (hle : s ≤ t) (h : ∀ u, 0 < u → u ≤ δ →
      f u = f 0 + s*u ∨ f u = f 0 + t*u) :
    SlopeAtZero f a b s ∨ SlopeAtZero f a b t := by
  by_cases hs : ∃ v, 0 < v ∧ v ≤ δ ∧ f v = f 0 + s*v
  · obtain ⟨v, hv, hvd, hq⟩ := hs
    left
    refine ⟨0, v, ha, le_rfl, hv.le, hvd.trans hb, hv, ?_⟩
    intro u hu huv
    rw [sub_zero]
    rcases eq_or_lt_of_le hu with h₀ | h₀
    · rw [← h₀]; ring
    rcases eq_or_lt_of_le huv with rfl | hu'
    · exact hq
    rcases h u h₀ (huv.trans hvd) with h₁ | h₂
    · exact h₁
    have hcv := hc 0 u v ha h₀ hu' (hvd.trans hb)
    rw [h₂, hq] at hcv
    have hts : t ≤ s := by
      apply le_of_mul_le_mul_right _ h₀
      apply le_of_mul_le_mul_right _ hv
      linarith
    rwa [hle.antisymm hts]
  · right
    refine ⟨0, δ, ha, le_rfl, hd.le, hb, hd, ?_⟩
    intro u hu hud
    rw [sub_zero]
    rcases eq_or_lt_of_le hu with h₀ | h₀
    · rw [← h₀]; ring
    exact (h u h₀ hud).resolve_left (fun h₁ => hs ⟨u, h₀, hud, h₁⟩)

/-- If two affine planes describe a neighborhood of a crease, the
positive half of the chord starts in an affine piece of one of them.
This follows directly from convexity, even when the two slopes agree. -/
theorem ChordConvex.one_of_two {f : ℝ → ℝ} {a b s t δ : ℝ}
    (hc : ChordConvex f a b) (ha : a ≤ 0) (hd : 0 < δ) (hb : δ ≤ b)
    (h : ∀ u, 0 < u → u ≤ δ → f u = f 0 + s*u ∨ f u = f 0 + t*u) :
    SlopeAtZero f a b s ∨ SlopeAtZero f a b t := by
  rcases le_total s t with hst | hts
  · exact smaller_slope hc ha hd hb hst h
  · exact (smaller_slope hc ha hd hb hts (fun u hu h₀ => (h u hu h₀).symm)).symm

variable {adj : V → V → Prop} {ext : V → ℕ → Prop} {s : V → ℝ}

/-- Face data and paths in the physical disk for each dual edge.
An exterior node is anchored just inside its boundary segment, at a
point incident to only its own original gap. Its face can be empty.
Adjacent inner nodes may also refer to the same untriangulated face. -/
structure PhysicalPaths (F : PhysicalLines D E X) (adj : V → V → Prop)
    (ext : V → ℕ → Prop) (s : V → ℝ) where
  face : V → Set D
  closed : ∀ f, IsClosed (face f)
  affine : ∀ f, ∃ d b : ℝ, ∀ x ∈ face f,
    F.raised x = s f * F.axis x + d * F.transverse x + b
  anchor : V → D
  inside : ∀ f, F.inside (anchor f)
  inner : ∀ f, (¬ ∃ j, ext f j) → anchor f ∈ interior (face f)
  outer : ∀ f i, ext f i → s f = (X i : ℝ) ∧ ∀ j, F.gap j (anchor f) → j = i
  path : ∀ f g, adj f g → ∃ c : ℝ → D, Continuous c ∧ c 0 = anchor f ∧ c 1 = anchor g ∧
    ∀ t, F.inside (c t) ∧ c t ∈ interior (face f ∪ face g)

namespace PhysicalPaths

variable {F : PhysicalLines D E X} (P : PhysicalPaths F adj ext s)

private theorem retain (f : V) (x : D) : ∃ ε > 0, ∀ y, dist y x < ε →
    y ∈ P.face f → x ∈ P.face f := by
  by_cases hx : x ∈ P.face f
  · exact ⟨1, zero_lt_one, fun _ _ _ => hx⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (P.closed f).isOpen_compl x hx
  exact ⟨ε, hε, fun _ h h' => False.elim (hb h h')⟩

private theorem difference {x : D} (hx : F.inside x) (f : V)
    {t : ℝ} (hl : F.lo x ≤ t) (hr : t ≤ F.hi x)
    (ha : x ∈ P.face f) (hb : F.move x t ∈ P.face f) :
    (F.raised ∘ F.move x) t = (F.raised ∘ F.move x) 0 + s f * t := by
  obtain ⟨d, b, he⟩ := P.affine f
  obtain ⟨h₁, h₂⟩ := F.straight _ hx t hl hr
  rw [Function.comp_apply, Function.comp_apply, F.origin _ hx, he _ ha, he _ hb, h₁, h₂]
  ring

/-- Derive the incident slope alternatives from closed physical faces,
their affine heights and the local union condition on a dual path. -/
theorem one_slope {f g : V} {x : D} (hx : F.inside x)
    (hp : x ∈ interior (P.face f ∪ P.face g)) : F.slope x (s f) ∨ F.slope x (s g) := by
  obtain ⟨a, ha, hu⟩ := Metric.isOpen_iff.mp isOpen_interior x hp
  obtain ⟨b, hb, hf⟩ := P.retain f x
  obtain ⟨c, hc, hg⟩ := P.retain g x
  obtain ⟨h₁, h₂⟩ := F.bounds _ hx
  let r := min a (min b c)
  have hr : 0 < r := lt_min ha (lt_min hb hc)
  let δ := min (F.hi x) (r/2)
  have hδ : 0 < δ := lt_min h₂ (by linarith)
  have hδ' : δ ≤ F.hi x := min_le_left _ _
  apply (F.convex_raised _ hx).one_of_two h₁.le hδ hδ'
  intro u hu₀ huδ
  have hul := h₁.le.trans hu₀.le
  have hur := huδ.trans hδ'
  have hdist : dist (F.move x u) x < r := by
    have H := F.length _ hx u 0 hul hur h₁.le h₂.le
    rw [F.origin _ hx, sub_zero, abs_of_pos hu₀] at H
    have H' : δ ≤ r/2 := min_le_right _ _
    linarith
  obtain ⟨hda, hdbc⟩ := lt_min_iff.mp hdist
  obtain ⟨hdb, hdc⟩ := lt_min_iff.mp hdbc
  rcases interior_subset (hu hda) with h | h
  · exact Or.inl (P.difference hx f hul hur (hf _ hdb h) h)
  · exact Or.inr (P.difference hx g hul hur (hg _ hdc h) h)

private def node (f : V) : Trace E X := by
  classical
  exact if h : ∃ i, ext f i then singletonTrace E X h.choose else F.trace (P.inside f)

private theorem anchor_meets (f : V) (i : ℕ) (h : ext f i) :
    (F.trace (P.inside f)).meets i ∧ F.gap i (P.anchor f) := by
  obtain ⟨hl, hr⟩ := F.bounds _ (P.inside f)
  obtain ⟨w, hw, hgap⟩ := F.meets_at (P.inside f) hl.le hr.le
  rw [F.origin _ (P.inside f)] at hgap
  have he := (P.outer f i h).2 w hgap
  rw [← he]
  exact ⟨hw, hgap⟩

private theorem outside_node (f : V) (i : ℕ) (h : ext f i) (v : ℕ)
    (hv : (P.node f).meets v) : v = i := by
  have he : ∃ j, ext f j := ⟨i, h⟩
  simp only [node, he, ↓reduceDIte] at hv
  obtain ⟨k, _, hk⟩ := hv
  change he.choose = v at hk
  exact hk.symm.trans ((P.outer f i h).2 _ (P.anchor_meets f _ he.choose_spec).2)

private theorem node_subset (f : V) (v : ℕ) (hv : (P.node f).meets v) :
    (F.trace (P.inside f)).meets v := by
  by_cases h : ∃ i, ext f i
  · rw [P.outside_node f h.choose h.choose_spec v hv]
    exact (P.anchor_meets f h.choose h.choose_spec).1
  · simpa only [node, h, ↓reduceDIte] using hv

private theorem node_supports (f : V) : (P.node f).supports (s f) := by
  by_cases h : ∃ i, ext f i
  · simp only [node, h, ↓reduceDIte, (P.outer f _ h.choose_spec).1]
    exact singleton_supports _
  · simp only [node, h, ↓reduceDIte]
    apply F.supports
    have H := P.one_slope (f := f) (g := f) (P.inside f) (by simpa using P.inner f h)
    exact H.elim id id

private theorem trace_congr {x y : D} (he : x = y) (hx : F.inside x) (hy : F.inside y) :
    F.trace hx = F.trace hy := by
  subst y
  rfl

/-- Convert the physical data to a sweep, including synthetic singleton
traces at the split exterior leaves. -/
def sweep : Sweep E X adj ext s where
  trace := P.node
  node := P.node_supports
  outside := P.outside_node
  bridge := by
    intro f g h
    obtain ⟨c, hc, h₀, h₁, hp⟩ := P.path f g h
    let p : ℝ → Trace E X := fun t => F.trace (hp t).1
    have hs : Stable p := F.stable hc (fun t => (hp t).1)
    have he₀ : p 0 = F.trace (P.inside f) := trace_congr h₀ _ _
    have he₁ : p 1 = F.trace (P.inside g) := trace_congr h₁ _ _
    let q : ℝ → Trace E X := fun t => if t = 0 then P.node f else p t
    have hq : Stable q := stable_replace hs 0 (P.node f) (by
      intro v hv
      rw [he₀]
      exact P.node_subset f v hv)
    have h' := stable_replace hq 1 (P.node g) (by
      intro v hv
      simp only [q, one_ne_zero, ↓reduceIte, he₁]
      exact P.node_subset g v hv)
    refine ⟨fun t => if t = 1 then P.node g else q t, by simp [q], by simp, h', ?_⟩
    intro t
    by_cases h₁ : t = 1
    · simp only [h₁, ↓reduceIte]
      exact Or.inr (P.node_supports g)
    simp only [h₁, ↓reduceIte]
    by_cases h₀ : t = 0
    · simp only [q, h₀, ↓reduceIte]
      exact Or.inl (P.node_supports f)
    simp only [q, h₀, ↓reduceIte]
    rcases P.one_slope (hp t).1 (hp t).2 with h | h
    · exact Or.inl (F.supports (hp t).1 h)
    · exact Or.inr (F.supports (hp t).1 h)

end PhysicalPaths
end
end GilbertPollak.Rows
end

/-! ## ThreePoint -/
section
/-!
The three-terminal inequality in the Euclidean plane. Complex multiplication
by a suitable sixth root of unity constructs an equilateral triangle on one
of the two shorter sides. The choice of sign works also for degenerate input.
-/
set_option autoImplicit false

namespace GilbertPollak.Plane
open scoped ComplexConjugate

private theorem cosine (x y : ℂ) :
    ‖x - y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * (x * conj y).re := by
  simp only [Complex.sq_norm, Complex.normSq_sub]

/-- The shorter sides have an included angle of at least sixty degrees,
expressed using a dot product to avoid division by either length. -/
private theorem shorter_sides (x y : ℂ) (hx : ‖x‖ ≤ ‖x - y‖) (hy : ‖y‖ ≤ ‖x - y‖) :
    2 * (x * conj y).re ≤ ‖x * conj y‖ := by
  have hx2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hy2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  rw [cosine] at hx2 hy2
  rw [norm_mul, Complex.norm_conj]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · linarith only [hy2, mul_le_mul_of_nonneg_left h (norm_nonneg x)]
  · linarith only [hx2, mul_le_mul_of_nonneg_left h (norm_nonneg y)]

private theorem cross_bound (w : ℂ) (h : 2 * w.re ≤ ‖w‖) :
    ‖w‖ + w.re ≤ Real.sqrt 3 * |w.im| := by
  have hnon : 0 ≤ ‖w‖ + w.re := by
    linarith only [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs,
    ← Complex.sq_norm_sub_sq_re]
  linarith only [mul_nonneg hnon (sub_nonneg.mpr h)]

/-- Choose the sign of the sixty-degree rotation using the oriented area. -/
private theorem choose_rotation (w : ℂ) (h : 2 * w.re ≤ ‖w‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖1 - r‖ = 1 ∧ 2 * (w * conj r).re ≤ -‖w‖ := by
  let t := if w.im ≤ 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)
  have ht : t^2 = 3/4 := by
    unfold t
    split <;> simp only [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      <;> norm_num
  have hs : 2 * w.im * t = -Real.sqrt 3 * |w.im| := by
    unfold t
    split
    · next him => rw [abs_of_nonpos him]; ring
    · next him => rw [abs_of_nonneg (le_of_not_ge him)]; ring
  let r : ℂ := ⟨1/2, t⟩
  have hr : ‖r‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg r) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (1/2 : ℝ) * (1/2) + t*t = 1^2
    linarith only [ht]
  have hc : 1 - r = conj r := by
    apply Complex.ext
    · change (1 : ℝ) - 1/2 = 1/2
      norm_num
    · change (0 : ℝ) - t = -t
      ring
  refine ⟨r, hr, by rw [hc, Complex.norm_conj, hr], ?_⟩
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  dsimp only [r]
  linarith only [hs, cross_bound w h]

private theorem equilateral_bound (x y : ℂ) (hx : ‖x‖ ≤ ‖x - y‖)
    (hy : ‖y‖ ≤ ‖x - y‖) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖1 - r‖ = 1 ∧
      (Real.sqrt 3 / 2) * (‖x‖ + ‖y‖) ≤ ‖x - r*y‖ := by
  obtain ⟨r, hr, hr', hd⟩ := choose_rotation (x * conj y) (shorter_sides x y hx hy)
  rw [norm_mul, Complex.norm_conj] at hd
  have he : x * conj (r*y) = (x * conj y) * conj r := by
    rw [map_mul]
    ring
  have hy' : ‖r*y‖ = ‖y‖ := by rw [norm_mul, hr, one_mul]
  refine ⟨r, hr, hr', ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cosine, he, hy', mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hd, sq_nonneg (‖x‖ - ‖y‖)]

private theorem rotation_triangle (a b c o r : ℂ) (hr : ‖r‖ = 1) (hr' : ‖1 - r‖ = 1) :
    ‖(b-a) - r*(c-a)‖ ≤ dist o a + dist o b + dist o c := by
  have he : (b-a) - r*(c-a) = (1-r)*(o-a) + (b-o) + r*(o-c) := by ring
  rw [he]
  calc
    _ ≤ ‖(1-r)*(o-a) + (b-o)‖ + ‖r*(o-c)‖ := norm_add_le _ _
    _ ≤ ‖(1-r)*(o-a)‖ + ‖b-o‖ + ‖r*(o-c)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      rw [dist_comm o b]
      simp only [dist_eq_norm, norm_mul, hr, hr', one_mul]

/-- When bc is a longest side, the two edges through a form a shortest
spanning tree. Compare its length with the three segments to any point o. -/
theorem three_point (a b c o : ℂ) (hab : dist a b ≤ dist b c)
    (hac : dist a c ≤ dist b c) :
    (Real.sqrt 3 / 2) * (dist a b + dist a c) ≤ dist o a + dist o b + dist o c := by
  have hb : dist a b = ‖b-a‖ := by rw [dist_comm, dist_eq_norm]
  have hc : dist a c = ‖c-a‖ := by rw [dist_comm, dist_eq_norm]
  have hbc : dist b c = ‖(b-a) - (c-a)‖ := by
    rw [dist_eq_norm, show b-a-(c-a) = b-c by ring]
  rw [hb, hbc] at hab
  rw [hc, hbc] at hac
  obtain ⟨r, hr, hr', h⟩ := equilateral_bound (b-a) (c-a) hab hac
  rw [hb, hc]
  exact h.trans (rotation_triangle a b c o r hr hr')

end GilbertPollak.Plane
end

/-! ## Triangles -/
section
/-!
The Euclidean Steiner ratio for at most three distinct terminals, including
sharpness. The lower bound compares with every finite connected competitor.
No existence theorem for a minimizing Steiner tree is used.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

theorem mst_pair_le (a b : ℂ) : mst {a,b} ≤ dist a b := by
  have hj : Joins {a,b} {(a,b)} := by
    apply joins_at.mpr
    intro c hc x hx
    rw [mem_singleton.mp hx]
    exact (hc (a,b) (mem_singleton_self _)).symm
  have hs : ({(a,b)} : Graph) ⊆ ({a,b} : Finset ℂ) ×ˢ {a,b} := by simp
  simpa [len] using mst_le hs hj

theorem mst_triple_le (a b c : ℂ) : mst {a,b,c} ≤ dist a b + dist a c := by
  have h := mst_union (P := {a,b}) (Q := {a,c}) (a := a) (by simp) (by simp)
  have he : ({a,b} ∪ {a,c} : Finset ℂ) = {a,b,c} := by
    ext
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [he] at h
  exact h.trans (add_le_add (mst_pair_le _ _) (mst_pair_le _ _))

private theorem longest_side_bound (a b c o : ℂ)
    (hab : dist a b ≤ dist b c) (hac : dist a c ≤ dist b c) :
    rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c :=
  (mul_le_mul_of_nonneg_left (mst_triple_le a b c) rho_pos.le).trans
    (three_point a b c o hab hac)

/-- Take a longest side in any of the three positions. -/
theorem mst_tripod_bound (a b c o : ℂ) :
    rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
  have h₁ (h : dist a b ≤ dist a c) (k : dist b c ≤ dist a c) :
      rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
    have h' := longest_side_bound b a c o (by rw [dist_comm b a]; exact h) k
    have he : ({b,a,c} : Finset ℂ) = {a,b,c} := by ext; simp [or_left_comm]
    rw [he] at h'
    linarith only [h']
  have h₂ (h : dist a c ≤ dist a b) (k : dist b c ≤ dist a b) :
      rho * mst {a,b,c} ≤ dist o a + dist o b + dist o c := by
    have h' := longest_side_bound c a b o (by rw [dist_comm c a]; exact h)
      (by rw [dist_comm c b]; exact k)
    have he : ({c,a,b} : Finset ℂ) = {a,b,c} := by
      ext
      simp [or_left_comm, or_comm]
    rw [he] at h'
    linarith only [h']
  rcases le_total (dist a b) (dist a c) with h | h
  · rcases le_total (dist a c) (dist b c) with k | k
    · exact longest_side_bound _ _ _ _ (h.trans k) k
    · exact h₁ h k
  · rcases le_total (dist a b) (dist b c) with k | k
    · exact longest_side_bound _ _ _ _ k (h.trans k)
    · exact h₂ h k

private theorem one_tip {a : ℂ} {P : Finset ℂ} {l : ℝ}
    (t : Branch a P l) (h : P.card ≤ 1) :
    ∃ b, P = {b} ∧ l = dist a b := by
  cases t with
  | tip a b => exact ⟨b, rfl, rfl⟩
  | fork _ _ u v hd =>
    rw [card_union_of_disjoint hd] at h
    have hu := card_pos.mpr u.nonempty
    have hv := card_pos.mpr v.nonempty
    omega

private theorem two_tips_bound {a : ℂ} {P : Finset ℂ} {l : ℝ}
    (t : Branch a P l) (h : P.card ≤ 2) : rho * mst (insert a P) ≤ l := by
  cases t with
  | tip a b =>
    exact (mul_le_of_le_one_left (mst_nonneg _) rho_le).trans (mst_pair_le a b)
  | fork a o u v hd =>
    rw [card_union_of_disjoint hd] at h
    have hu := card_pos.mpr u.nonempty
    have hv := card_pos.mpr v.nonempty
    obtain ⟨b,hb,hl⟩ := one_tip u (by omega)
    obtain ⟨c,hc,hr⟩ := one_tip v (by omega)
    rw [hb,hc,hl,hr,singleton_union,dist_comm a o]
    exact mst_tripod_bound a b c o

/-- Gilbert–Pollak for up to three terminals in the ordinary Euclidean plane. -/
theorem steiner_ratio_card_le_three (P : Finset ℂ) (h : P.card ≤ 3) :
    rho * mst P ≤ steiner P := by
  by_cases hn : P.card ≤ 1
  · rw [small_mst hn, mul_zero]
    exact steiner_nonneg P
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  have he : (P.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have ht : (P.erase a).card ≤ 2 := by rw [card_erase_of_mem ha]; omega
  have H := (branch_bound (a := a) he (rho * mst (insert a (P.erase a)))).2
    (fun _ t => two_tips_bound t ht)
  rwa [insert_erase ha] at H

/-- Given any one edge, a terminal outside its endpoints must be reached by
some other edge. Loops may be present but cannot cross the singleton cut. -/
private theorem another_edge {P : Finset ℂ} {F : Graph}
    (hp : P.card = 3) (hj : Joins P F) (e : ℂ × ℂ) :
    ∃ f ∈ F, f.1 ≠ f.2 ∧ f ≠ e := by
  have outside (Q : Finset ℂ) (hq : Q.card ≤ 2) : ∃ x ∈ P, x ∉ Q := by
    by_contra! h
    have hc := card_le_card (show P ⊆ Q from fun {x} hx => h x hx)
    omega
  obtain ⟨x,hx,hxe⟩ := outside {e.1,e.2} (by
    have h := card_insert_le e.1 ({e.2} : Finset ℂ)
    rw [card_singleton] at h
    exact h)
  obtain ⟨y,hy,hyx⟩ := outside {x} (by simp)
  simp only [mem_insert, mem_singleton, not_or] at hxe hyx
  by_contra! h
  let c (z : ℂ) : ℤ := if z = x then 1 else 0
  have hc (f) (hf : f ∈ F) : c f.1 = c f.2 := by
    by_cases hn : f.1 = f.2
    · rw [hn]
    rw [h f hf hn]
    simp [c,Ne.symm hxe.1,Ne.symm hxe.2]
  have bad := hj c hc y hy x hx
  simp [c,hyx] at bad

theorem unit_triangle_mst (a b c : ℂ) (hab : dist a b = 1)
    (hac : dist a c = 1) (hbc : dist b c = 1) :
    ({a,b,c} : Finset ℂ).card = 3 ∧ mst {a,b,c} = 2 := by
  have ha : a ≠ b := dist_pos.mp (by rw [hab]; norm_num)
  have hb : a ≠ c := dist_pos.mp (by rw [hac]; norm_num)
  have hc : b ≠ c := dist_pos.mp (by rw [hbc]; norm_num)
  have hp : ({a,b,c} : Finset ℂ).card = 3 := by
    rw [card_insert_of_notMem (by simp [ha,hb]),
      card_insert_of_notMem (by simp [hc]), card_singleton]
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · have h := mst_triple_le a b c
    rw [hab,hac] at h
    linarith only [h]
  obtain ⟨F,hs,hj,hlen⟩ := mst_attained {a,b,c}
  have hu (e : ℂ × ℂ) (he : e ∈ F) (hne : e.1 ≠ e.2) : dist e.1 e.2 = 1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hs he)
    simp only [mem_insert, mem_singleton] at hx hy
    have hba := (dist_comm b a).trans hab
    have hca := (dist_comm c a).trans hac
    have hcb := (dist_comm c b).trans hbc
    grind
  obtain ⟨e,he,hne,_⟩ := another_edge hp hj (0,0)
  obtain ⟨f,hf,hnf,hfe⟩ := another_edge hp hj e
  calc
    (2 : ℝ) = len {f,e} := by
      rw [len, sum_insert (by simpa using hfe), sum_singleton, hu f hf hnf, hu e he hne]
      norm_num
    _ ≤ len F := len_mono (insert_subset hf (singleton_subset_iff.mpr he))
    _ = _ := hlen

/-- The unit equilateral triangle with base from 0 to 1 attains the ratio.
The branch through its center gives the matching upper bound. -/
theorem three_point_sharp :
    ∃ P : Finset ℂ, P.card = 3 ∧ mst P = 2 ∧ steiner P = Real.sqrt 3 := by
  let a : ℂ := ⟨0,0⟩
  let b : ℂ := ⟨1,0⟩
  let c : ℂ := ⟨1/2,Real.sqrt 3 / 2⟩
  let o : ℂ := ⟨1/2,Real.sqrt 3 / 6⟩
  have hd : dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧
      dist a o = Real.sqrt 3 / 3 ∧ dist o b = Real.sqrt 3 / 3 ∧
      dist o c = Real.sqrt 3 / 3 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      dsimp only [a,b,c,o]
      linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨hab,hac,hbc,hao,hob,hoc⟩ := hd
  obtain ⟨hcard,hm⟩ := unit_triangle_mst a b c hab hac hbc
  have hne : b ≠ c := dist_pos.mp (by rw [hbc]; norm_num)
  have ht := (Branch.fork a o (.tip o b) (.tip o c) (by simp [hne])).ge_steiner
  rw [singleton_union, hao, hob, hoc] at ht
  have hl := steiner_ratio_card_le_three {a,b,c} hcard.le
  rw [hm, rho] at hl
  exact ⟨_,hcard,hm,le_antisymm (by linarith only [ht]) (by linarith only [hl])⟩

end GilbertPollak.Plane
end
end
