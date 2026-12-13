import LinkChart
import Jump

/-! Transport of the two constant labels along an oriented link.
Only the initial mark of an oriented chord needs a signed analysis. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas.Jump
open Set Metric
variable {D : Type} [MetricSpace D] {A : Atlas D}
  {p q x : D} {F G S : Set D} (J : A.Jump S p q)
  {i j : ℤ}

private theorem bridge {f : ℝ → D} (hf : ContinuousOn f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hi : ∀ t ∈ Ioo a b, A.inside (f t) ∧ f t ∉ S)
    (h₁ : ∃ r > 0, ∀ t ∈ Ioo a b, dist t a < r → J.value (f t) = i)
    (h₂ : ∃ r > 0, ∀ t ∈ Ioo a b, dist t b < r → J.value (f t) = j) :
    i = j := by
  obtain ⟨r, hr, h⟩ := h₁
  obtain ⟨s, hs, k⟩ := h₂
  have hc : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.mp
    (show a ∈ closure (Ioo a b) by rw [hc]; exact ⟨le_rfl,hab.le⟩) r hr
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp
    (show b ∈ closure (Ioo a b) by rw [hc]; exact ⟨hab.le,le_rfl⟩) s hs
  rw [← h u hu (by rwa [dist_comm]),← k v hv (by rwa [dist_comm])]
  have sub : Ioo a b ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
  apply J.same (isPreconnected_Ioo.image f (hf.mono sub)) _ (mem_image_of_mem f hu)
    (mem_image_of_mem f hv)
  rintro _ ⟨t,ht,rfl⟩
  exact hi t ht

private theorem at_end {f : ℝ → D} (hf : ContinuousOn f (Icc 0 1))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hi : ∀ t ∈ Ioo (0 : ℝ) 1, A.inside (f t))
    (h : J.Trace F i) (hx : f a ∈ F) {U : Set ℝ} (hu : U ⊆ Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ t ∈ U, dist t a < r → J.value (f t) = i := by
  obtain ⟨r, hr, hh⟩ := h _ hx
  obtain ⟨s, hs, he⟩ := Metric.continuousOn_iff.mp hf a ha r hr
  exact ⟨s,hs,fun t ht ht' => hh _ (he t (Ioo_subset_Icc_self (hu ht)) ht') (hi t (hu ht))⟩

theorem corner_away (wall : A.Wall S p q) (cx : A.Corner x F G)
    (hx : ¬ A.inside x) (hp : x ≠ p) (hq : x ≠ q)
    (hF : J.Trace F i) (hG : J.Trace G j) : i = j := by
  have out : x ∈ (insert p (insert q S))ᶜ := by
    simp [hp,hq,show x ∉ S from fun h => hx (A.wall_inside wall h)]
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (wall_compact wall).isClosed.isOpen_compl x out
  obtain ⟨C⟩ := cx r hr
  apply J.bridge C.cont le_rfl le_rfl zero_lt_one _
    (J.at_end C.cont ⟨le_rfl,zero_le_one⟩ C.inside hF C.first Subset.rfl)
    (J.at_end C.cont ⟨zero_le_one,le_rfl⟩ C.inside hG C.last Subset.rfl)
  intro t ht
  exact ⟨C.inside t ht,fun hz => h (mem_ball.mpr ((C.small t ht).trans_lt C.lt))
    (Or.inr (Or.inr hz))⟩

theorem corner_start (wall : A.Wall S p q) (cp : A.Corner p F G)
    (hF : J.Trace F i) (hG : J.Trace G j) : i = 0 ∧ j = 1 := by
  obtain ⟨d,hd,hd'⟩ := ray_wall wall
  obtain ⟨C⟩ := cp d hd
  obtain ⟨y,hy,h₁,h₂,unique,side⟩ := hd' C.r C.pos C.lt
  obtain ⟨u,hu,he⟩ := C.covers y (A.wall_inside wall hy) h₁ h₂
  subst y
  have outside (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hne : t ≠ u) :
      A.inside (C.f t) ∧ C.f t ∉ S :=
    ⟨C.inside t ht,fun h => hne (C.simple ht hu (unique _ h (C.radius t ht)))⟩
  obtain ⟨δ,hδ,orient⟩ := C.orientation u hu
  have bef : Ioo 0 u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2.le
  have aft : Ioo u 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1.le
  constructor
  · apply J.bridge C.cont le_rfl hu.2.le hu.1
      (fun t ht => outside _ (bef ht) ht.2.ne)
      (J.at_end C.cont ⟨le_rfl,zero_le_one⟩ C.inside hF C.first bef)
    obtain ⟨r,hr,h⟩ := J.right _ hy
    obtain ⟨s,hs,hh⟩ := Metric.continuousOn_iff.mp C.cont u (Ioo_subset_Icc_self hu) r hr
    refine ⟨min s δ,lt_min hs hδ,?_⟩
    intro t ht ht'
    exact h _ (hh t (Ioo_subset_Icc_self (bef ht)) (lt_min_iff.mp ht').1)
      ((side _).2 ((orient t (bef ht) (lt_min_iff.mp ht').2).2 ht.2)) (C.inside _ (bef ht))
  · symm
    apply J.bridge C.cont hu.1.le le_rfl hu.2
      (fun t ht => outside _ (aft ht) ht.1.ne') _
      (J.at_end C.cont ⟨zero_le_one,le_rfl⟩ C.inside hG C.last aft)
    obtain ⟨r,hr,h⟩ := J.left _ hy
    obtain ⟨s,hs,hh⟩ := Metric.continuousOn_iff.mp C.cont u (Ioo_subset_Icc_self hu) r hr
    refine ⟨min s δ,lt_min hs hδ,?_⟩
    intro t ht ht'
    exact h _ (hh t (Ioo_subset_Icc_self (aft ht)) (lt_min_iff.mp ht').1)
      ((side _).1 ((orient t (aft ht) (lt_min_iff.mp ht').2).1 ht.1)) (C.inside _ (aft ht))

end GilbertPollak.Plane.Atlas.Jump
#print axioms GilbertPollak.Plane.Atlas.Jump.corner_away
#print axioms GilbertPollak.Plane.Atlas.Jump.corner_start
