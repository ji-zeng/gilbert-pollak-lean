import Atlas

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

#print axioms GilbertPollak.Plane.Atlas.line_exists

