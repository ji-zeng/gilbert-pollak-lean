import RegionPaths

/-!
Connectedness of the adjacency graph of the regions. A label that agrees
across every wall extends to a locally constant label on the interior.
The argument uses only neighborhoods where the closures of two regions
cover the neighborhood, without any condition on the boundary of the disk.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

/-- Local equality of integer labels on a preconnected metric subspace
implies equality at any two of its points. -/
theorem eq_on_preconnected {D : Type*} [MetricSpace D] {S : Set D}
    (hs : IsPreconnected S) (f : D → ℤ)
    (hf : ∀ x ∈ S, ∃ r > 0, ∀ z ∈ ball x r, z ∈ S → f z = f x)
    {x y : D} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  refine hs.induction₂ (fun z w => f z = f w) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨r, hr, he⟩ := hf z hz
  exact Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, fun w hw => (he w hw.1 hw.2).symm⟩

/-- All region labels coincide if labels agree across each specified
pair and those pairs cover the interior outside the open regions. -/
theorem region_chain {D E : Type*} [MetricSpace D] (A : Atlas D) {U : Set D}
    (ho : IsOpen U) (hi : U ⊆ {x | A.inside x}) (hc : IsPreconnected {x | A.inside x})
    (left right : E → Region U)
    (cover : ∀ x, A.inside x → x ∉ U → ∃ e, x ∈ closure (left e).pts ∧
      x ∈ closure (right e).pts ∧ x ∈ interior (closure (left e).pts ∪ closure (right e).pts))
    (f : Region U → ℤ) (hf : ∀ e, f (left e) = f (right e)) (v w : Region U) :
    f v = f w := by
  -- An open region meeting the closure of another region equals it.
  have same (C K : Region U) {z : D} (hz : z ∈ C.pts) (hk : z ∈ closure K.pts) :
      C = K := by
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp hk C.pts (A.region_open ho hi C) hz
    have hu := C.subset ha
    exact (Region.eq_of_mem ha hu).symm.trans (Region.eq_of_mem ha' hu)
  -- In a region itself use that region on both sides. Outside the
  -- interior the choice has no mathematical role.
  have neighbors (x : D) : ∃ C K : Region U, A.inside x →
      x ∈ closure C.pts ∧ f C = f K ∧ x ∈ interior (closure C.pts ∪ closure K.pts) := by
    by_cases h : A.inside x
    · by_cases hu : x ∈ U
      · let C := Region.atPoint hu
        have hx : x ∈ C.pts := Region.mem hu
        refine ⟨C, C, fun _ => ⟨subset_closure hx, rfl, ?_⟩⟩
        exact interior_maximal (subset_closure.trans subset_union_left)
          (A.region_open ho hi C) hx
      · obtain ⟨e, he, _, hnb⟩ := cover x h hu
        exact ⟨left e, right e, fun _ => ⟨he, hf e, hnb⟩⟩
    · exact ⟨v, v, fun hx => (h hx).elim⟩
  choose L R hLR using neighbors
  -- At a nearby point z the chosen region L z accumulates at z.
  -- A point of that region in the covering neighborhood identifies it
  -- with one of the two regions supplying the common label at x.
  have loc (x : D) (hx : x ∈ {x | A.inside x}) :
      ∃ r > 0, ∀ z ∈ ball x r, z ∈ {x | A.inside x} → f (L z) = f (L x) := by
    obtain ⟨_, he, hnb⟩ := hLR x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hnb
    refine ⟨r, hr, ?_⟩
    intro z hz hz'
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp (hLR z hz').1 (ball x r) isOpen_ball hz
    rcases interior_subset (hsub ha) with hL | hR
    · exact congrArg f (same (L z) (L x) ha' hL)
    · exact (congrArg f (same (L z) (R x) ha' hR)).trans he.symm
  obtain ⟨x, hx⟩ := v.nonempty
  obtain ⟨y, hy⟩ := w.nonempty
  have hx' := hi (v.subset hx)
  have hy' := hi (w.subset hy)
  rw [same v (L x) hx (hLR x hx').1, same w (L y) hy (hLR y hy').1]
  exact eq_on_preconnected hc (fun z => f (L z)) loc hx' hy'

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.eq_on_preconnected
#print axioms GilbertPollak.Plane.Atlas.region_chain
