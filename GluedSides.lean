import Stars
set_option autoImplicit false
noncomputable section

/-! Locate the possible contacts between different gap labels.
The assertion is about the actual quotient of all numbered triangles. -/
namespace GilbertPollak.Plane
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

namespace Gap
variable {s t : ℂ}

theorem Trail.indexed_step {L : List ℂ} (h : Trail S P a b L t)
    (p : ℕ → ℂ) (reg : ∀ i x, (b::L)[i]? = some x → p i = x) (n : ℕ) (hn : n < L.length) :
    Step S P (p n) (p (n+1)) := by
  induction h generalizing n p with
  | last => simp at hn
  | @step a b c t L edge corner rest ih =>
    cases n with
    | zero =>
      rw [reg 0 b rfl,reg 1 c rfl]
      exact rest.first
    | succ n =>
      exact ih (fun i => p (i+1)) (fun i x hg => reg (i+1) x (by simpa using hg)) n
        (by simpa using hn)

theorem Plan.step (G : Plan S P s t) (u v : ℕ)
    (h : (u = G.last ∧ v = 0) ∨ (u < G.C.inner.length ∧ v = u + 1)) :
    Step S P (G.pos u) (G.pos v) := by
  rcases h with ⟨rfl,rfl⟩|⟨hu,rfl⟩
  · rw [show G.pos G.last = s from G.slots.first.1,G.slots.first.2]
    exact G.C.trail.first
  · exact G.C.trail.indexed_step G.pos (fun i x hi => by
      simpa only [zero_add] using G.slots.2.1 i x hi) u hu

theorem Plan.exterior (G : Plan S P s t) (hs : s ∈ P) (u : ℕ)
    (hu : G.C.inner.length ≤ u) (hl : u ≤ G.last) : G.pos u ∈ P := by
  let k := G.last - u
  have hk : k < (s :: G.C.outside).length := by
    simp only [List.length_cons,k,last] at *
    omega
  have he := G.slots.2.2 k _ (List.getElem?_eq_getElem hk)
  change G.pos (G.last - k) = _ at he
  rw [show G.last - k = u by unfold k; omega] at he
  rw [he]
  rcases List.mem_cons.mp (List.getElem_mem hk) with ht|ht
  · rwa [ht]
  · exact G.C.marked _ ht

end Gap

namespace Plans
variable (G : Plans R S)

theorem bank_step {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    Gap.Step S (insert a P) (G.site x d) (G.site x (d+1)) :=
  (G x.1).step _ _ h

theorem cross_tree {x y : G.Index} {z : ℂ} (ne : x.1 ≠ y.1) (h : z ∈ G.common x y) :
    z ∈ S := by
  obtain ⟨d,e,hp,hz⟩ := G.mem_common.mp h
  have hb := (hp.2.2.resolve_left (fun f => ne f.1)).2.1
  exact (G.bank_step hb).sub hz

/-- Every inter-gap contact requires an elementary bank identification
at this same point. Indirect identifications at vertices are allowed. -/
theorem crossing {i j : ℕ} {u : G.Point} (hi : G.gap i u) (hj : G.gap j u) (ne : i ≠ j) :
    ∃ x y : G.Index, x.1.val = i ∧ y.1.val ≠ i ∧ u ∈ G.seams.part x ∧
      u ∈ G.seams.part y ∧ G.seams.pos u ∈ G.common x y := by
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := hj
  have h : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx',hy'⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x y := h.2
  obtain ⟨v,hv,w,hw,hvw⟩ :=
    linked {v | v.1.val = i ∧ u ∈ G.seams.part v} ⟨hx,hx'⟩
      (fun e => ne (Eq.trans (Eq.symm e.1) hy))
  have hw' : u ∈ G.seams.part w := by
    change w ∈ u.val.2
    rw [G.seams.incident hv.2]
    exact G.pasting.glued_pair hvw
  exact ⟨v,w,hv.1,fun e => hw ⟨e,hw'⟩,hv.2,hw',hvw⟩

theorem meet_on_tree {i j : ℕ} {u : G.Point} (hi : G.gap i u) (hj : G.gap j u)
    (ne : i ≠ j) : G.sheets.p u ∈ S := by
  obtain ⟨x,y,hx,hy,_,_,h⟩ := G.crossing hi hj ne
  exact G.cross_tree (fun e => hy ((congrArg Fin.val e).symm.trans hx)) h

def outside (x : G.Index) (d : Fin 3) : Prop :=
  (G x.1).C.inner.length ≤ G.slot x d ∧ G.slot x (d+1) = G.slot x d + 1 ∧
  G.slot x (d+1) ≤ (G x.1).last

theorem outside_terminals {x : G.Index} {d : Fin 3} (h : G.outside x d) :
    G.site x d ∈ insert a P ∧ G.site x (d+1) ∈ insert a P := by
  have hi := Nat.le_of_lt_succ x.1.isLt
  have hs := R.site_mem (show Network.nextMark R.n x.1 ≤ R.n by
    unfold Network.nextMark
    split <;> omega)
  rcases h with ⟨hu,he,hl⟩
  exact ⟨(G x.1).exterior hs _ hu (by omega),(G x.1).exterior hs _ (by omega) hl⟩

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.bank_step
#print axioms GilbertPollak.Plane.Plans.meet_on_tree
#print axioms GilbertPollak.Plane.Plans.outside_terminals


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem dart_in {q : Gap.Face} {L : List Gap.Face} (h : q ∈ L) :
    (q.1,q.2.1) ∈ Gap.darts L ∧ (q.2.1,q.2.2) ∈ Gap.darts L ∧
      (q.2.2,q.1) ∈ Gap.darts L := by
  induction L with
  | nil => simp at h
  | cons r L ih =>
    rcases List.mem_cons.mp h with rfl|g
    · simp [Gap.darts]
    · obtain ⟨h₁,h₂,h₃⟩ := ih g
      simp [Gap.darts,h₁,h₂,h₃]

private theorem area_sum (a b c d : ℂ) {u v : ℝ} (h : u+v=1) :
    area a b (u • c + v • d) = u * area a b c + v * area a b d := by
  rw [show u = 1-v by linarith]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem on_side {a b z : ℂ} (h : z ∈ segment ℝ a b) : area a b z = 0 := by
  obtain ⟨u,v,_,_,he,rfl⟩ := h
  rw [area_sum _ _ _ _ he]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

private theorem off_sides {a b c z : ℂ} (ht : 0 < area a b c)
    (h : z ∈ openSegment ℝ a b) : 0 < area b c z ∧ 0 < area c a z := by
  obtain ⟨u,v,hu,hv,he,rfl⟩ := h
  have ha : area b c b = 0 := by simp [area,wedge]
  have hb : area c a a = 0 := by unfold area wedge; ring
  rw [area_sum _ _ _ _ he,area_sum _ _ _ _ he,ha,hb,mul_zero,mul_zero,add_zero,zero_add]
  rw [← cycle a b c,cycle c a b]
  exact ⟨mul_pos hu ht,mul_pos hv ht⟩

namespace Plans
variable (G : Plans R S)

theorem dart (x : G.Index) (d : Fin 3) :
    (G.slot x d,G.slot x (d+1)) ∈ Gap.darts (G x.1).faces := by
  have hh := dart_in (q := G.face x) (L := (G x.1).faces) (List.get_mem _ x.2)
  fin_cases d
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem outside_free {x : G.Index} {d : Fin 3} (h : G.outside x d) (y : G.Index) (e : Fin 3) :
    ¬ G.Match x y d e := by
  rintro ⟨_,_,⟨he,h₁,h₂⟩|⟨_,h₃,_⟩⟩
  · have hm := G.dart y e
    rw [← he,← h₁,← h₂] at hm
    exact (((G x.1).incidence.2 _ _).mpr (.inl ⟨Nat.zero_le _,h.2⟩)).2 hm
  · unfold bank at h₃
    unfold outside at h
    omega

theorem cyclic (x : G.Index) (d : Fin 3) :
    0 < area (G.site x d) (G.site x (d+1)) (G.site x (d+2)) := by
  have H := G.positive x
  fin_cases d
  · exact H
  · rw [cycle] at H
    exact H
  · rw [cycle,cycle] at H
    exact H

theorem side_index {x : G.Index} {z : ℂ} {d e : Fin 3}
    (h : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (g : z ∈ segment ℝ (G.site x e) (G.site x (e+1))) : e = d := by
  obtain ⟨h₁,h₂⟩ := off_sides (G.cyclic x d) h
  have he := on_side g
  have tr : ∀ i j : Fin 3, j = i ∨ (j = i+1 ∧ j+1 = i+2) ∨ (j = i+2 ∧ j+1 = i) := by decide
  rcases tr d e with h|⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact h
  · rw [g₂,g₁] at he
    exact (h₁.ne' he).elim
  · rw [g₂,g₁] at he
    exact (h₂.ne' he).elim

/-- On an open exposed side, *every* incident tile is the original
triangle, even in the presence of arbitrary overlapping images. -/
theorem exposed_single {x y : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (hy : u ∈ G.seams.part y) : y = x := by
  by_contra hn
  have hh : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx,hy⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
  obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl hn
  have hv' : v = x := hv
  subst v
  obtain ⟨e,f,hp,he⟩ := G.mem_common.mp hw
  have eq := G.side_index hz he
  subst e
  exact G.outside_free h w f hp

theorem exposed_label {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (i : ℕ) (g : G.gap i u) : i = x.1.val := by
  obtain ⟨y,rfl,hy⟩ := g
  rw [G.exposed_single h hx hz hy]

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.exposed_single
#print axioms GilbertPollak.Plane.Plans.exposed_label


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem to_triangle {U : Set ℂ} {a b c z : ℂ} (cv : Convex ℝ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hg : 0 ≤ area a b z) (hu : 0 < area b c z) (hv : 0 < area c a z) : z ∈ U := by
  let u := area b c z
  let v := area c a z
  let w := area a b z
  have he : u • a + v • b + w • c = (u+v+w) • z := by
    apply Complex.ext <;>
      simp only [u,v,w,area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hp : 0 < u+v := add_pos hu hv
  have hs : 0 < u+v+w := add_pos_of_pos_of_nonneg hp hg
  have hy : (u+v)⁻¹ • (u • a + v • b) ∈ U := by
    rw [smul_add,smul_smul,smul_smul]
    exact cv ha hb (mul_nonneg (inv_nonneg.mpr hp.le) hu.le)
      (mul_nonneg (inv_nonneg.mpr hp.le) hv.le) (by rw [← mul_add,inv_mul_cancel₀ hp.ne'])
  have ht := cv hy hc (mul_nonneg (inv_nonneg.mpr hs.le) hp.le)
      (mul_nonneg (inv_nonneg.mpr hs.le) hg) (by rw [← mul_add,inv_mul_cancel₀ hs.ne'])
  change ((u+v+w)⁻¹ * (u+v)) • _ + ((u+v+w)⁻¹ * w) • c ∈ U at ht
  rw [mul_smul,mul_smul,smul_inv_smul₀ hp.ne',← smul_add,he,inv_smul_smul₀ hs.ne'] at ht
  exact ht

namespace Plans
variable (G : Plans R S)

theorem side_support (x : G.Index) (d : Fin 3) {z : ℂ} (hz : z ∈ G.triangle x) :
    0 ≤ area (G.site x d) (G.site x (d+1)) z := by
  let a := G.site x d
  let b := G.site x (d+1)
  have hc : Convex ℝ {y | 0 ≤ area a b y} := by
    intro u hu v hv s t hs ht he
    change 0 ≤ area a b (s • u + t • v)
    rw [area_sum _ _ _ _ he]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
  have sub : range (G.site x) ⊆ {y | 0 ≤ area a b y} := by
    rintro _ ⟨e,rfl⟩
    change 0 ≤ area a b (G.site x e)
    have tr : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
    rcases tr d e with h|h|h
    · rw [h]; change 0 ≤ area a b a; simp [area,wedge]
    · rw [h]; change 0 ≤ area a b b; unfold area wedge; exact le_of_eq (by ring)
    · rw [h]; exact (G.cyclic x d).le
  exact convexHull_min sub hc hz

theorem side_local {x : G.Index} {d : Fin 3} {z : ℂ}
    (h : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    ∀ᶠ w in 𝓝 z, w ∈ G.triangle x ↔ 0 ≤ area (G.site x d) (G.site x (d+1)) w := by
  obtain ⟨hl,hr⟩ := off_sides (G.cyclic x d) h
  filter_upwards [Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hl, Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hr] with w hw hw'
  exact ⟨G.side_support x d,fun hg => to_triangle (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (mem_range_self d)) (subset_convexHull ℝ _ (mem_range_self (d+1)))
    (subset_convexHull ℝ _ (mem_range_self (d+2))) hg hw hw'⟩

theorem tile_image (x : G.Index) :
    G.sheets.p '' G.seams.part x = G.triangle x :=
  (G.seams.image x).trans (G.pasting.glued_tile x)

theorem exposed_tile {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    {T : Set G.Point} (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) :
    T = G.seams.part x := by
  obtain ⟨y,rfl⟩ := ht
  rw [G.exposed_single h hx hz hu]

def formAlong (a b : ℂ) : ℂ →L[ℝ] ℝ :=
  (b-a).re • Complex.imCLM - (b-a).im • Complex.reCLM

theorem along_shift (a b z w : ℂ) (h : area a b z = 0) :
    area a b (z+w) = formAlong a b w := by
  change area a b (z+w) = wedge (b-a) w
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at *
  linarith

theorem formAlong_ne (x : G.Index) (d : Fin 3) :
    formAlong (G.site x d) (G.site x (d+1)) ≠ 0 := by
  intro he
  have hp := G.cyclic x d
  change 0 < formAlong (G.site x d) (G.site x (d+1)) (G.site x (d+2) - G.site x d) at hp
  rw [he] at hp
  exact lt_irrefl (0 : ℝ) hp

/-- At every open exterior side the computed family has a planar
half-disk chart, with the half-plane determined by the oriented side. -/
theorem exposed_half {x : G.Index} {u : G.Point} {d : Fin 3} (h : G.outside x d)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u {w | 0 ≤ formAlong (G.site x d) (G.site x (d+1)) w}) := by
  have he := on_side (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp (G.side_local hz)
  have eq (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      G.sheets.p u + w ∈ G.sheets.p '' G.seams.part x ↔
        0 ≤ formAlong (G.site x d) (G.site x (d+1)) w := by
    have hd : dist (G.seams.pos u + w) (G.seams.pos u) < r := by
      rwa [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
    rw [G.tile_image]
    exact (hl hd).trans (by rw [along_shift _ _ _ _ he])
  refine ⟨⟨r,hr,by simp,?_,?_,?_⟩⟩
  · intro w hw
    exact ⟨_,mem_range_self x,hx,(eq w hw.1).mpr hw.2⟩
  · intro w hw T ht hu U hv hy ht' _
    have et := G.exposed_tile h hx hz ht hu
    have eu := G.exposed_tile h hx hz hv hy
    rwa [eu,← et,inter_self]
  · intro T ht hu w hw hmem
    rw [G.exposed_tile h hx hz ht hu] at hmem
    exact (eq w hw).mp hmem

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.side_local
#print axioms GilbertPollak.Plane.Plans.exposed_half


namespace GilbertPollak.Plane
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}

private theorem side_near {a b c z : ℂ} (ht : 0 < area a b c)
    (hz : z ∈ openSegment ℝ a b) :
    ∀ᶠ w in 𝓝 z, area a b w = 0 → w ∈ segment ℝ a b := by
  obtain ⟨hl,hr⟩ := off_sides ht hz
  filter_upwards [Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hl,Tendsto.eventually_lt tendsto_const_nhds
    (area_continuous _ _).continuousAt hr] with w hw hw'
  intro h
  have he : area b c w • a + area c a w • b + area a b w • c =
      (area b c w + area c a w + area a b w) • w := by
    apply Complex.ext <;>
      simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  rw [h,zero_smul,add_zero,add_zero] at he
  apply openSegment_subset_segment ℝ a b
  apply mem_openSegment_iff_div.mpr
  refine ⟨_,_,hw,hw',?_⟩
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,he,
    inv_smul_smul₀ (add_pos hw hw').ne']

namespace Plans
variable (G : Plans R S)

def Only (x : G.Index) (d : Fin 3) (y : G.Index) : Prop :=
  ∀ v e, G.Match x v d e → v = y

private theorem next_tile {x y w : G.Index} {d : Fin 3} {z : ℂ}
    (hx : G.Only x d y) (hz : z ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    (hw : z ∈ G.common x w) : w = y := by
  obtain ⟨e,f,hp,he⟩ := G.mem_common.mp hw
  have eq := G.side_index hz he
  subst e
  exact hx _ _ hp

/-- Pairwise uniqueness excludes a third tile at any open seam. -/
theorem paired_tiles {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1)))
    {T : Set G.Point} (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) :
    T = G.seams.part x ∨ T = G.seams.part y := by
  obtain ⟨w,rfl⟩ := ht
  by_cases hw : w ∈ ({x,y} : Set G.Index)
  · rcases mem_insert_iff.mp hw with hh | hh
    · exact .inl (congrArg _ hh)
    · exact .inr (congrArg _ (show w = y from hh))
  have hh : G.seams.pos u ∈ G.seams.seam x w := by
    rw [← G.seams.intersection]
    exact ⟨u,⟨hx,hu⟩,rfl⟩
  have linked : G.pasting.Linked (G.seams.pos u) x w := hh.2
  obtain ⟨v,hv,k,hk,hp⟩ := linked {x,y} (mem_insert _ _) hw
  exfalso
  apply hk
  rcases mem_insert_iff.mp hv with he | he
  · subst v
    rw [G.next_tile h hz hp]
    simp
  · have eq : v = y := he
    subst v
    rw [m.1,m.2.1,openSegment_symm] at hz
    rw [G.next_tile g hz hp]
    simp

/-- The asserted local disk at an open edge follows from the actual
side matching, as soon as the two opposite partners are unique. -/
theorem paired_full {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u Set.univ) := by
  have hz' : G.seams.pos u ∈ openSegment ℝ (G.site y e) (G.site y (e+1)) := by
    rwa [m.1,m.2.1,openSegment_symm] at hz
  have hy : u ∈ G.seams.part y := by
    change y ∈ u.val.2
    rw [G.seams.incident hx]
    exact G.pasting.glued_pair (G.mem_common.mpr ⟨d,e,m,openSegment_subset_segment ℝ _ _ hz⟩)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp
    ((G.side_local hz).and ((G.side_local hz').and (side_near (G.cyclic x d) hz)))
  have near (v : ℂ) (hv : v ∈ ball (0 : ℂ) r) :
      dist (G.seams.pos u + v) (G.seams.pos u) < r := by
    rwa [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
  have sub (v : ℂ) (hv : v ∈ ball (0 : ℂ) r)
      (hx' : G.sheets.p u + v ∈ G.sheets.p '' G.seams.part x)
      (hy' : G.sheets.p u + v ∈ G.sheets.p '' G.seams.part y) :
      G.sheets.p u + v ∈ G.sheets.p '' (G.seams.part x ∩ G.seams.part y) := by
    rw [G.tile_image] at hx' hy'
    obtain ⟨h₁,h₂,h₃⟩ := hl (near v hv)
    have ha := h₁.mp hx'
    have hb := h₂.mp hy'
    rw [← m.1,← m.2.1,Gap.reverse] at hb
    exact G.glued m (h₃ (by linarith))
  refine ⟨⟨r,hr,mem_univ _,?_,?_,fun _ _ _ _ _ _ => mem_univ _⟩⟩
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := hl (near v hv.1)
    rcases le_total 0 (area (G.site x d) (G.site x (d+1)) (G.seams.pos u + v)) with hpos|hneg
    · refine ⟨_,mem_range_self x,hx,?_⟩
      rw [G.tile_image]
      exact h₁.mpr hpos
    · refine ⟨_,mem_range_self y,hy,?_⟩
      rw [G.tile_image]
      apply h₂.mpr
      rw [← m.1,← m.2.1,Gap.reverse]
      exact neg_nonneg.mpr hneg
  · intro v hv T ht hu U hu' hu'' hT hU
    rcases G.paired_tiles m h g hx hz ht hu with rfl|rfl <;>
      rcases G.paired_tiles m h g hx hz hu' hu'' with rfl|rfl
    · rwa [inter_self]
    · exact sub v hv.1 hT hU
    · rw [inter_comm]; exact sub v hv.1 hU hT
    · rwa [inter_self]

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.paired_tiles
#print axioms GilbertPollak.Plane.Plans.paired_full


namespace GilbertPollak.Plane
open scoped Classical
open Set Gap

/-- An oriented pair determines its triangle occurrence, even if the
coordinates of several occurrences agree. -/
private theorem dart_index (F : List Gap.Face) (h : (Gap.darts F).Nodup)
    (i j : Fin F.length) (q : ℕ × ℕ)
    (hi : q ∈ Gap.darts [F.get i]) (hj : q ∈ Gap.darts [F.get j]) : i = j := by
  induction F with
  | nil => exact Fin.elim0 i
  | cons f F ih =>
    have he : Gap.darts (f::F) = Gap.darts [f] ++ Gap.darts F := rfl
    rw [he,List.nodup_append] at h
    have sub (n : Fin F.length) (hn : q ∈ Gap.darts [F.get n]) : q ∈ Gap.darts F := by
      have hh := dart_in (List.get_mem F n)
      simp only [Gap.darts,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    refine Fin.cases ?_ (fun u => ?_) i hi
    · intro hi
      refine Fin.cases ?_ (fun v => ?_) j hj
      · exact fun _ => rfl
      · exact fun hv => (h.2.2 q hi q (sub v hv) rfl).elim
    · intro hu
      refine Fin.cases ?_ (fun v => ?_) j hj
      · exact fun hj => (h.2.2 q hj q (sub u hu) rfl).elim
      · exact fun hv => congrArg Fin.succ (ih h.2.1 u v hu hv)

namespace Plans
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem one_dart (x : G.Index) (d : Fin 3) :
    (G.slot x d,G.slot x (d+1)) ∈ Gap.darts [G.face x] := by
  have hh := dart_in (q := G.face x) (L := [G.face x]) (by simp)
  fin_cases d
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem same_index {x y : G.Index} {d e : Fin 3}
    (hi : x.1 = y.1) (h₁ : G.slot x d = G.slot y e)
    (h₂ : G.slot x (d+1) = G.slot y (e+1)) : x = y := by
  have hm := G.one_dart x d
  rw [h₁,h₂] at hm
  have hn := G.one_dart y e
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i = j at hi
  subst j
  have he := dart_index (G i).faces (G i).incidence.1 u v _ hm hn
  rw [he]

theorem diagonal_only {x y : G.Index} {d e : Fin 3}
    (m : G.Match x y d e) (hi : x.1 = y.1) : G.Only x d y := by
  have hh := m.2.2.resolve_right (fun k => k.1 hi)
  have rev := G.dart y e
  rw [← hi,← hh.2.1,← hh.2.2] at rev
  have nb : ¬ G.bank x d := by
    intro hb
    have border : Gap.Border 0 (G x.1).last (G.slot x d) (G.slot x (d+1)) := by
      rcases hb with hl|⟨hlt,he⟩
      · exact .inr hl
      · exact .inl ⟨Nat.zero_le _,he,by unfold Gap.Plan.last; omega⟩
    exact (((G x.1).incidence.2 _ _).mpr border).2 rev
  intro v f hv
  obtain ⟨h₁,h₂,h₃⟩ := hv.2.2.resolve_right (fun k => nb k.2.1)
  exact G.same_index (d := f) (e := e) (h₁.symm.trans hi)
    (h₃.symm.trans hh.2.2) (h₂.symm.trans hh.2.1)

/-- The chart conclusion at matched interior diagonals has no partner
uniqueness hypothesis. -/
theorem diagonal_full {x y : G.Index} {d e : Fin 3} {u : G.Point}
    (m : G.Match x y d e) (hi : x.1 = y.1)
    (hx : u ∈ G.seams.part x)
    (hz : G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))) :
    Nonempty (G.sheets.Tiling u Set.univ) :=
  G.paired_full m (G.diagonal_only m hi) (G.diagonal_only (G.reverse m) hi.symm) hx hz

end Plans
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Plans.diagonal_only
#print axioms GilbertPollak.Plane.Plans.diagonal_full


namespace GilbertPollak.Plane.Plans
open scoped Classical Topology
open Set Gap Filter Metric
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

/-- At a point strictly to the left of all three darts the triangle is
the only incident tile and itself supplies a disk. -/
theorem face_full {x : G.Index} {u : G.Point} (hx : u ∈ G.seams.part x)
    (hz : ∀ d : Fin 3, 0 < area (G.site x d) (G.site x (d+1)) (G.seams.pos u)) :
    Nonempty (G.sheets.Tiling u Set.univ) := by
  have one (T : Set G.Point) (ht : T ∈ G.sheets.tiles) (hu : u ∈ T) : T = G.seams.part x := by
    obtain ⟨y,rfl⟩ := ht
    by_cases h : y = x
    · rw [h]
    have hh : G.seams.pos u ∈ G.seams.seam x y := by
      rw [← G.seams.intersection]
      exact ⟨u,⟨hx,hu⟩,rfl⟩
    have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
    obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl h
    have hv' : v = x := hv
    subst v
    obtain ⟨d,_,_,he⟩ := G.mem_common.mp hw
    exact ((hz d).ne' (on_side he)).elim
  have near (d : Fin 3) : ∀ᶠ z in 𝓝 (G.seams.pos u),
      0 < area (G.site x d) (G.site x (d+1)) z :=
    Tendsto.eventually_lt tendsto_const_nhds (area_continuous _ _).continuousAt (hz d)
  obtain ⟨r,hr,hl⟩ := Metric.eventually_nhds_iff.mp ((near 0).and ((near 1).and (near 2)))
  refine ⟨⟨r,hr,mem_univ _,?_,?_,fun _ _ _ _ _ _ => mem_univ _⟩⟩
  · intro w hw
    have hd : dist (G.seams.pos u + w) (G.seams.pos u) < r := by
      rw [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
      exact hw.1
    obtain ⟨h₁,h₂,h₃⟩ := hl hd
    refine ⟨_,mem_range_self x,hx,?_⟩
    rw [G.tile_image]
    exact to_triangle (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))) h₁.le h₂ h₃
  · intro w hw T ht hu U hv hy ht' _
    rwa [one U hv hy,← one T ht hu,inter_self]

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.face_full
