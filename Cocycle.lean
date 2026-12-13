import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.UrysohnsLemma

/-!
An integer cocycle on a two-set open cover.

First split the data over the reals using a cutoff constant on open
neighborhoods of the complementary closed sets. This works even for
unbounded data. The two real functions agree modulo one, so they give
a single continuous circle-valued map. Subtracting a global lift gives
integer-valued functions continuous on the respective open sets.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set

private theorem split_real {X : Type*} [MetricSpace X]
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (f : X → ℝ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ a b : X → ℝ, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x, a x - b x = f x := by
  have hsub : Vᶜ ⊆ U := fun x hx => (cover x).resolve_right hx
  obtain ⟨W, hw, hw₀, hw₁⟩ := normal_exists_closure_subset hv.isClosed_compl hu hsub
  have hsub' : Uᶜ ⊆ (closure W)ᶜ := compl_subset_compl.mpr hw₁
  obtain ⟨Z, hz, hz₀, hz₁⟩ :=
    normal_exists_closure_subset hu.isClosed_compl isClosed_closure.isOpen_compl hsub'
  have hd : Disjoint (closure W) (closure Z) :=
    disjoint_left.mpr fun _ h h' => hz₁ h' h
  obtain ⟨φ, hzero, hone, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hd
  let a (x : X) := φ x * f x
  let b (x : X) := (φ x - 1) * f x
  refine ⟨a, b, ?_, ?_, ?_⟩
  · apply hu.continuousOn_iff.mpr
    intro x hx
    by_cases h : x ∈ V
    · exact φ.continuous.continuousAt.mul (hf.continuousAt ((hu.inter hv).mem_nhds ⟨hx, h⟩))
    have hc : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
    refine hc.congr ((Filter.eventually_mem_set.mpr (hw.mem_nhds (hw₀ h))).mono ?_)
    intro y hy
    have he : φ y = 0 := hzero (subset_closure hy)
    simp [a, he]
  · apply hv.continuousOn_iff.mpr
    intro x hx
    by_cases h : x ∈ U
    · exact (φ.continuous.continuousAt.sub continuousAt_const).mul
        (hf.continuousAt ((hu.inter hv).mem_nhds ⟨h, hx⟩))
    have hc : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
    refine hc.congr ((Filter.eventually_mem_set.mpr (hz.mem_nhds (hz₀ h))).mono ?_)
    intro y hy
    have he : φ y = 1 := hone (subset_closure hy)
    simp [b, he]
  · intro x
    unfold a b
    rw [sub_mul, one_mul, sub_sub_cancel]

def CircleLift (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → AddCircle (1 : ℝ), Continuous f → ∃ g : X → ℝ, Continuous g ∧
    ∀ x, (g x : AddCircle (1 : ℝ)) = f x

theorem circle_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : CircleLift X := by
  intro f hf
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨z,hz⟩ := Quotient.exists_rep (f x₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts ⟨f,hf⟩ x₀ z hz
  exact ⟨F,F.continuous,fun x => congrFun hF x⟩

/-- An integer transition on a two-set cover is a coboundary if all
circle-valued maps have real lifts. -/
theorem open_cocycle_of_lift {X : Type*} [MetricSpace X] (lift : CircleLift X)
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V) (f : X → ℤ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ g h : X → ℤ, ContinuousOn g U ∧ ContinuousOn h V ∧
      ∀ x ∈ U ∩ V, g x - h x = f x := by
  have emb := Int.isClosedEmbedding_coe_real.isEmbedding
  have hf' : ContinuousOn (fun x => (f x : ℝ)) (U ∩ V) := emb.continuousOn_iff.mp hf
  obtain ⟨a, b, ha, hb, hab⟩ := split_real U V hu hv cover _ hf'
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  have he (x : X) : q (a x) = q (b x) := by
    apply sub_eq_zero.mp
    unfold q
    rw [← AddCircle.coe_sub, hab, AddCircle.coe_eq_zero_iff]
    exact ⟨f x, by rw [zsmul_eq_mul, mul_one]⟩
  have hcont : Continuous (q ∘ a) := by
    have hU := cov.continuous.comp_continuousOn ha
    have hV : ContinuousOn (q ∘ a) V :=
      (cov.continuous.comp_continuousOn hb).congr (fun x _ => he x)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (cover x).elim (fun hx => hU.continuousAt (hu.mem_nhds hx))
      (fun hx => hV.continuousAt (hv.mem_nhds hx))
  obtain ⟨F, hcF, hF⟩ := lift (q ∘ a) hcont
  have integral (x : X) : ∃ n : ℤ, (n : ℝ) = a x - F x := by
    have heq : q (F x) = q (a x) := hF x
    have hzero : q (a x - F x) = 0 := by
      unfold q at heq ⊢
      rw [AddCircle.coe_sub, heq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    exact ⟨n, by rwa [zsmul_eq_mul, mul_one] at hn⟩
  choose g hg using integral
  refine ⟨g, fun x => g x - f x, ?_, ?_, fun _ _ => sub_sub_cancel _ _⟩
  · apply emb.continuousOn_iff.mpr
    exact (ha.sub hcF.continuousOn).congr (fun x _ => hg x)
  · apply emb.continuousOn_iff.mpr
    refine (hb.sub hcF.continuousOn).congr ?_
    intro x _
    change ((g x - f x : ℤ) : ℝ) = b x - F x
    rw [Int.cast_sub, hg, sub_right_comm, ← hab, sub_sub_cancel]

theorem open_cocycle {X : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V) (f : X → ℤ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ g h : X → ℤ, ContinuousOn g U ∧ ContinuousOn h V ∧
      ∀ x ∈ U ∩ V, g x - h x = f x :=
  open_cocycle_of_lift circle_lift U V hu hv cover f hf

end GilbertPollak.Plane

#print axioms GilbertPollak.Plane.open_cocycle_of_lift

#print axioms GilbertPollak.Plane.open_cocycle
