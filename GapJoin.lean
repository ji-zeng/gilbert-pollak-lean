import MeshLocal
import MeshStack
import TraceContact
import BankSupport

/-! A shared side has the required convex interior portion, identifies
a subtree layout, and supports the two adjacent gap heights. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Rows Atlas Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S) {f : ℕ → List ℂ}

private theorem side_interval (hs : G.Simple) (hp : G.bankPairs)
    {x : G.Index} {d : Fin 3} (ho : ¬ G.outside x d) :
    G.sheets.Interval (I := G.inside) {z | G.ClosedSide x d z.val} := by
  refine ⟨⟨G.seams.part x,mem_range_self x,fun _ h => h.1⟩,?_,?_⟩
  · have hm : midpoint ℝ (G.site x d) (G.site x (d+1)) ∈
        openSegment ℝ (G.site x d) (G.site x (d+1)) := midpoint_mem_openSegment _ _
    have ht := G.side_sub x d (openSegment_subset_segment ℝ _ _ hm)
    rw [← G.tile_image] at ht
    obtain ⟨u,hu,he⟩ := ht
    have hu' : G.OpenSide x d u := ⟨hu,show G.sheets.p u ∈ _ by rwa [he]⟩
    exact ⟨⟨u,G.open_inside hs hp ho hu'⟩,hu,openSegment_subset_segment ℝ _ _ hu'.2⟩
  · let p := fun u : {u | G.inside u} => G.sheets.p u
    have he : p '' {z | G.ClosedSide x d z.val} =
        p '' (Subtype.val ⁻¹' G.seams.part x) ∩ segment ℝ (G.site x d) (G.site x (d+1)) := by
      ext z
      constructor
      · rintro ⟨u,⟨hu,hz⟩,rfl⟩
        exact ⟨⟨u,hu,rfl⟩,hz⟩
      · rintro ⟨⟨u,hu,rfl⟩,hz⟩
        exact ⟨u,⟨hu,hz⟩,rfl⟩
    change Convex ℝ (p '' {z | G.ClosedSide x d z.val})
    rw [he]
    exact (G.tile_inside x).2.inter (convex_segment _ _)

theorem shared (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i j : ℕ) (he : R.E i j) :
    G.sheets.Interval (I := G.inside) {u | G.gap i u.val ∧ G.gap j u.val} := by
  obtain ⟨x,y,d,e,_,_,_,_,m,h⟩ := G.shared_side T hf reg he
  simp_rw [h]
  exact G.side_interval (G.simple_of_trace T hf) (G.pairs_of_trace T hf)
    (fun ho => G.outside_free ho y e m)

private theorem param {c d z : ℂ} (h : c ≠ d) (hz : z ∈ segment ℝ c d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ z = c + t • ray c d := by
  rw [segment_eq_image'] at hz
  obtain ⟨s,⟨hs,hs'⟩,rfl⟩ := hz
  refine ⟨s * dist c d,mul_nonneg hs dist_nonneg,
    mul_le_of_le_one_left dist_nonneg hs',?_⟩
  have hn : (↑(dist c d) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  have e : dist c d • ray c d = d - c := by rw [Complex.real_smul,ray,mul_div_cancel₀ _ hn]
  rw [mul_smul,e]

theorem contact (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i j : ℕ) (u : G.Point) (he : R.E i j) (hi : G.gap i u) (hj : G.gap j u) :
    ∃ (c d : ℂ) (F : Edges) (Q : Finset ℂ) (r : ℝ),
      Layout R.u R.p R.X R.Y i j F c d Q r ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ dist c d ∧ G.sheets.p u = c + t • ray c d) ∧
      (G.inside u → G.sheets.Supported u {v |
        (G.gap i v → wedge (ray c d) (G.sheets.p v - c) ≤ 0) ∧
        (G.gap j v → 0 ≤ wedge (ray c d) (G.sheets.p v - c))}) := by
  obtain ⟨x,y,d,e,hx,hy,bx,by',m,h⟩ := G.shared_side T hf reg he
  have tx := G.step_of_bank hf bx
  have ty := G.step_of_bank hf by'
  rw [hx] at tx
  rw [hy,← m.1,← m.2.1] at ty
  obtain ⟨F,Q,r,L⟩ := T.layout_of_steps he tx ty
  have hxu := (h u).mp ⟨hi,hj⟩
  have hyu : G.ClosedSide y e u := by
    refine ⟨G.matched_mem m hxu,?_⟩
    rw [← m.1,← m.2.1,segment_symm]
    exact hxu.2
  refine ⟨_,_,F,Q,r,L,param (T.edge_in_tree ty).1 (by rw [segment_symm]; exact hxu.2),?_⟩
  intro hu
  obtain ⟨s,hs,near⟩ := G.incident_near u
  refine ⟨s,hs,?_⟩
  intro v hv hd
  have inc : G.Incident u v := near v hv hd
  constructor
  · rintro ⟨z,hz,hv'⟩
    have e₁ : z.1 = x.1 := Fin.ext (hz.trans hx.symm)
    exact Gap.area_ray_rev (G.bank_support T hf reg bx hxu hu e₁ (inc.1 z hv') (G.tri_mem hv'))
  · rintro ⟨z,hz,hv'⟩
    have e₁ : z.1 = y.1 := Fin.ext (hz.trans hy.symm)
    rw [m.1,m.2.1]
    exact Gap.area_ray (G.bank_support T hf reg by' hyu hu e₁ (inc.1 z hv') (G.tri_mem hv'))

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.shared
#print axioms GilbertPollak.Plane.Plans.contact
