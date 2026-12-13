import Atlas

/-!
Finiteness of open straight chords between marked points of a flat disk.
Only a local finite-fiber condition at the starting marks is needed.
All points and sets of points are intrinsic to the disk.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas

open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- Finitely many lifts of each developed point in some neighborhood of
each mark. A finite cover by injective sectors suffices. -/
def FiniteSectors (M : Finset D) : Prop :=
  ∀ a ∈ M, ∃ r > 0, ∀ w : ℂ, {z : D | dist z a < r ∧ A.dev z = w}.Finite

theorem finiteSectors_of_cover (M : Finset D)
    (h : ∀ a ∈ M, ∃ r > 0, ∃ K : Set (Set D), K.Finite ∧ ball a r ⊆ ⋃₀ K ∧
      ∀ U ∈ K, InjOn A.dev U) : A.FiniteSectors M := by
  intro a ha
  obtain ⟨r, hr, K, hK, hcov, hinj⟩ := h a ha
  refine ⟨r, hr, ?_⟩
  intro w
  let fiber (U : Set D) := {z ∈ U | A.dev z = w}
  have hf (U : Set D) (hU : U ∈ K) : (fiber U).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hinj U hU hx.1 hy.1 (hx.2.trans hy.2.symm)
  apply (hK.biUnion hf).subset
  intro z hz
  obtain ⟨U, hU, hmem⟩ := hcov hz.1
  exact mem_biUnion hU (show z ∈ fiber U from ⟨hmem, hz.2⟩)

/-- The interiors of straight segments with both endpoints in M, taken
as subsets of D. Different parametrizations contribute only once. -/
def chordSets (M : Finset D) : Set (Set D) :=
  {S | ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo ∈ M ∧ L.move L.hi ∈ M ∧ S = L.move '' Ioo L.lo L.hi}

/-- Two continuous interior lifts of the same path that meet once
must agree everywhere on a connected parameter interval. -/
theorem lifts_eqOn {I : Set ℝ} (hI : IsPreconnected I) {p q : ℝ → D}
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hi : ∀ t ∈ I, A.inside (p t))
    (hdev : ∀ t ∈ I, A.dev (p t) = A.dev (q t))
    {s : ℝ} (hs : s ∈ I) (he : p s = q s) : EqOn p q I := by
  intro t ht
  have h : p s = q s ↔ p t = q t := by
    refine hI.induction₂ (fun u v => p u = q u ↔ p v = q v) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hs ht
    intro u hu
    have close (r : ℝ) (hr : 0 < r) : ∃ d > 0, ∀ v ∈ I, dist v u < d →
        dist (p v) (p u) < r ∧ dist (q v) (q u) < r := by
      obtain ⟨a, ha, hp'⟩ := Metric.continuousOn_iff.mp hp u hu r hr
      obtain ⟨b, hb, hq'⟩ := Metric.continuousOn_iff.mp hq u hu r hr
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro v hv h
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
      exact ⟨hp' v hv h₁, hq' v hv h₂⟩
    apply Metric.mem_nhdsWithin_iff.mpr
    by_cases h : p u = q u
    · obtain ⟨r, hr, _, hball, _⟩ := A.chart _ (hi _ hu)
      obtain ⟨d, hd, hc⟩ := close r hr
      refine ⟨d, hd, ?_⟩
      intro v hv
      obtain ⟨h₁, h₂⟩ := hc v hv.2 hv.1
      rw [← h] at h₂
      have h' := hball _ h₁ _ h₂
      rw [hdev v hv.2, dist_self] at h'
      exact ⟨fun _ => dist_eq_zero.mp h'.symm, fun _ => h⟩
    · have hpos := dist_pos.mpr h
      obtain ⟨d, hd, hc⟩ := close (dist (p u) (q u) / 2) (by linarith)
      refine ⟨d, hd, ?_⟩
      intro v hv
      obtain ⟨h₁, h₂⟩ := hc v hv.2 hv.1
      refine ⟨fun h₀ => False.elim (h h₀), ?_⟩
      intro hv'
      rw [dist_comm, hv'] at h₁
      exfalso
      linarith [dist_triangle (p u) (q v) (q u)]
  exact h.mp he

/-- Arclength and direction are fixed by the ordered endpoints whenever
a chord exists. -/
private def spanLength (a b : D) := dist (A.dev b) (A.dev a)

private def direction (a b : D) : ℂ :=
  (A.spanLength a b)⁻¹ • (A.dev b - A.dev a)

private def domain (a b : D) := Ioo (0 : ℝ) (A.spanLength a b)

/-- A reparametrized chord starts at time zero. -/
private structure Lifted (a b : D) (p : ℝ → D) : Prop where
  continuous : ContinuousOn p (A.domain a b)
  inside : ∀ t ∈ A.domain a b, A.inside (p t)
  dev : ∀ t ∈ A.domain a b, A.dev (p t) = A.dev a + t • A.direction a b
  near : ∀ t ∈ A.domain a b, dist (p t) a ≤ t

private def pairChords (a b : D) : Set (Set D) :=
  {S | 0 < A.spanLength a b ∧ ∃ p, A.Lifted a b p ∧ S = p '' A.domain a b}

private theorem normalize {x : D} {v : ℂ} (hv : ‖v‖ = 1) (L : A.Line x v) :
    L.move '' Ioo L.lo L.hi ∈ A.pairChords (L.move L.lo) (L.move L.hi) := by
  let a := L.move L.lo
  let b := L.move L.hi
  have hlt : L.lo < L.hi := L.bounds.1.trans L.bounds.2
  have h₀ : A.dev a = A.dev x + L.lo • v := L.straight _ ⟨le_rfl, hlt.le⟩
  have h₁ : A.dev b = A.dev x + L.hi • v := L.straight _ ⟨hlt.le, le_rfl⟩
  have hdiff : A.dev b - A.dev a = (L.hi-L.lo) • v := by
    rw [h₁, h₀, add_sub_add_left_eq_sub, sub_smul]
  have hlen : A.spanLength a b = L.hi - L.lo := by
    rw [spanLength, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hv, mul_one,
      abs_of_pos (sub_pos.mpr hlt)]
  have hdir : A.direction a b = v := by
    rw [direction, hlen, hdiff, inv_smul_smul₀ (sub_pos.mpr hlt).ne']
  let p := fun t => L.move (L.lo + t)
  have hparam (t : ℝ) (ht : t ∈ A.domain a b) :
      L.lo < L.lo+t ∧ L.lo+t < L.hi := by
    obtain ⟨hl, hr⟩ := ht
    rw [hlen] at hr
    constructor <;> linarith
  have hclose (t : ℝ) (ht : t ∈ A.domain a b) : L.lo+t ∈ Icc L.lo L.hi :=
    ⟨(hparam t ht).1.le, (hparam t ht).2.le⟩
  refine ⟨hlen.symm ▸ sub_pos.mpr hlt, p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε, hε, ?_⟩
    intro u hu hdist
    have H := L.length _ (hclose u hu) _ (hclose t ht)
    rw [add_sub_add_left_eq_sub, ← Real.dist_eq] at H
    exact H.trans_lt hdist
  · intro t ht
    exact L.interior _ (hparam t ht).1 (hparam t ht).2
  · intro t ht
    change A.dev (L.move (L.lo+t)) = A.dev a + t • A.direction a b
    rw [L.straight _ (hclose t ht), h₀, hdir, add_smul, add_assoc]
  · intro t ht
    have H := L.length _ (hclose t ht) _ ⟨le_rfl, hlt.le⟩
    rw [add_sub_cancel_left, abs_of_pos ht.1] at H
    exact H
  · ext y
    constructor
    · rintro ⟨u, ⟨hl, hr⟩, rfl⟩
      refine ⟨u-L.lo, ⟨sub_pos.mpr hl, ?_⟩, ?_⟩
      · change u-L.lo < A.spanLength a b
        rw [hlen]
        linarith
      · simp [p]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨L.lo+u, hparam u hu, rfl⟩

/-- For a fixed ordered pair, evaluate a short distance after the
initial endpoint. Each possible intrinsic value determines at most one
open chord, by uniqueness of the interior lift. -/
private theorem finite_pair {a b : D} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℂ, {z : D | dist z a < r ∧ A.dev z = w}.Finite) :
    (A.pairChords a b).Finite := by
  by_cases hab : 0 < A.spanLength a b
  · let t := min (A.spanLength a b / 2) (r/2)
    have ht : t ∈ A.domain a b := by
      have h₀ : t ≤ A.spanLength a b / 2 := min_le_left _ _
      exact ⟨lt_min (by linarith) (by linarith), by linarith⟩
    have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let w := A.dev a + t • A.direction a b
    let B := {z : D | dist z a < r ∧ A.dev z = w}
    have hB : B.Finite := hf w
    let C (z : D) : Set (Set D) :=
      {S | ∃ p, A.Lifted a b p ∧ p t = z ∧ S = p '' A.domain a b}
    have one (z : D) : (C z).Subsingleton := by
      rintro _ ⟨p, hp, hpz, rfl⟩ _ ⟨q, hq, hqz, rfl⟩
      have he := A.lifts_eqOn (I := A.domain a b) isPreconnected_Ioo
        hp.continuous hq.continuous hp.inside
        (fun u hu => (hp.dev u hu).trans (hq.dev u hu).symm) ht (hpz.trans hqz.symm)
      exact he.image_eq
    apply (hB.biUnion (t := C) (fun z _ => (one z).finite)).subset
    rintro S ⟨_, p, hp, hS⟩
    have hz : p t ∈ B := ⟨(hp.near t ht).trans_lt htr, hp.dev t ht⟩
    exact mem_biUnion hz (show S ∈ C (p t) from ⟨p, hp, rfl, hS⟩)
  · apply (Set.finite_empty (α := Set D)).subset
    exact fun _ h => False.elim (hab h.1)

/-- The set of all possible open chords is finite, including every
distinct lift between boundary marks. -/
theorem finite_chords (A : Atlas D) (M : Finset D) (sector : A.FiniteSectors M) :
    (A.chordSets M).Finite := by
  have H (a : D) (ha : a ∈ (M : Set D)) :
      (⋃ b ∈ (M : Set D), A.pairChords a b).Finite := by
    obtain ⟨r, hr, hf⟩ := sector a ha
    exact M.finite_toSet.biUnion (fun _ _ => A.finite_pair hr hf)
  apply (M.finite_toSet.biUnion H).subset
  rintro S ⟨x, v, hv, L, ha, hb, rfl⟩
  apply mem_biUnion (show L.move L.lo ∈ (M : Set D) from ha)
  apply mem_biUnion (show L.move L.hi ∈ (M : Set D) from hb)
  exact A.normalize hv L

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.finiteSectors_of_cover
#print axioms GilbertPollak.Plane.Atlas.lifts_eqOn
#print axioms GilbertPollak.Plane.Atlas.finite_chords

