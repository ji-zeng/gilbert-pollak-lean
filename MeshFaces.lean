import MeshBase

/-! Face incidence at a vertex and convexity after deleting the boundary. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem side_zero {a b z : ℂ} (h : z ∈ segment ℝ a b) : area a b z = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [area,add_sub_cancel_left]
  simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem tri_mem {x : G.Index} {u : G.Point} (h : u ∈ G.seams.part x) :
    G.seams.pos u ∈ G.triangle x := by
  rw [← G.tile_image]
  exact ⟨u,h,rfl⟩

theorem third (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  revert i j
  decide

theorem corner_end {x : G.Index} {d e : Fin 3}
    (h : G.site x e ∈ segment ℝ (G.site x d) (G.site x (d+1))) :
    e = d ∨ e = d+1 := by
  rcases third d e with h|h|he
  · exact .inl h
  · exact .inr h
  · rw [he] at h
    exact ((G.cyclic x d).ne' (side_zero h)).elim

theorem unique_site (x : G.Index) : Function.Injective (G.site x) := by
  intro d e h
  rcases third d e with he|he|he
  · exact he.symm
  · rw [he] at h
    have hp := G.cyclic x d
    rw [← h] at hp
    simp [area,wedge] at hp
  · rw [he] at h
    have hp := G.cyclic x d
    rw [← h] at hp
    simp [area,wedge] at hp

theorem unique_corner (x : G.Index) : Function.Injective (G.corner x) :=
  fun _ _ h => G.unique_site x (congrArg G.seams.pos h)

/-- A tag for any non-bank vertex. The tag is retained on every
elementary identification, independently of the developed position. -/
def tag (i : Fin (R.n + 1)) (k : ℕ) : Option (Fin (R.n + 1) × ℕ) :=
  if G.bankSlot i k then none else some (i,k)

theorem bankSlot_pair {x : G.Index} {d : Fin 3} (h : G.bank x d) :
    G.bankSlot x.1 (G.slot x d) ∧ G.bankSlot x.1 (G.slot x (d+1)) := by
  unfold bankSlot
  rcases h with ⟨he,hz⟩|⟨hl,he⟩
  · exact ⟨.inl he,.inr (by omega)⟩
  · exact ⟨.inr hl.le,.inr (by omega)⟩

theorem tag_match {x y : G.Index} {d e : Fin 3} (m : G.Match x y d e) :
    G.tag x.1 (G.slot x d) = G.tag y.1 (G.slot y (e+1)) := by
  rcases m.2.2 with ⟨he,h,_⟩|⟨_,hx,hy⟩
  · rw [he,h]
  · simp [tag,(G.bankSlot_pair hx).1,(G.bankSlot_pair hy).2]


theorem corner_class {x y : G.Index} {d : Fin 3} (h : G.corner x d ∈ G.seams.part y) :
    ∃ e, G.corner y e = G.corner x d ∧ G.tag y.1 (G.slot y e) = G.tag x.1 (G.slot x d) := by
  let U := {z : G.Index | ∃ e, G.corner z e = G.corner x d ∧
    G.tag z.1 (G.slot z e) = G.tag x.1 (G.slot x d)}
  have hh : G.site x d ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨_,⟨G.corner_mem x d,h⟩,rfl⟩
  have linked : G.pasting.Linked (G.site x d) x y := hh.2
  by_contra hn
  obtain ⟨v,⟨i,hi,ht⟩,w,hw,hvw⟩ := linked U ⟨d,rfl,rfl⟩ hn
  obtain ⟨k,j,m,hz⟩ := G.mem_common.mp hvw
  have he : G.site v i = G.site x d := congrArg G.seams.pos hi
  rw [← he] at hz
  apply hw
  rcases G.corner_end hz with rfl|eq
  · exact ⟨j+1,(G.matched_corner m).symm.trans hi,(G.tag_match m).symm.trans ht⟩
  · rw [eq] at hi ht
    exact ⟨j,(G.matched_corner (G.reverse m)).trans hi,(G.tag_match (G.reverse m)).trans ht⟩

theorem corner_transport {x y : G.Index} {d : Fin 3} (h : G.corner x d ∈ G.seams.part y) :
    ∃ e, G.corner y e = G.corner x d := by
  obtain ⟨e,he,_⟩ := G.corner_class h
  exact ⟨e,he⟩

theorem tag_eq {i j k m u} (hx : G.Slot i k u) (hy : G.Slot j m u) :
    G.tag i k = G.tag j m := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := hx
  obtain ⟨y,e,rfl,rfl,he⟩ := hy
  obtain ⟨f,hf,ht⟩ := G.corner_class (show G.corner x d ∈ G.seams.part y by
    rw [← he]; exact G.corner_mem _ _)
  rw [G.unique_corner y (hf.trans he.symm)] at ht
  exact ht.symm

theorem slot_unique (hs : G.Simple) {i k m u} (hx : G.Slot i k u) (hy : G.Slot i m u) : k = m := by
  have h := G.tag_eq hx hy
  by_cases hb : G.bankSlot i k <;> by_cases hc : G.bankSlot i m
  · exact hs i k m hb hc ((G.slot_pos hx).symm.trans (G.slot_pos hy))
  · simp [tag,hb,hc] at h
  · simp [tag,hb,hc] at h
  · simpa [tag,hb,hc] using h

theorem slot_separate {i j k m u} (h : i ≠ j) (hx : G.Slot i k u) (hy : G.Slot j m u) :
    G.bankSlot i k := by
  by_contra hn
  have he := G.tag_eq hx hy
  by_cases hj : G.bankSlot j m <;> simp [tag,hn,hj,h] at he

theorem strict_inside {x : G.Index} {u : G.Point} (hx : u ∈ G.seams.part x)
    (h : ∀ d, 0 < area (G.site x d) (G.site x (d+1)) (G.seams.pos u)) :
    G.inside u ∧ ∀ y, u ∈ G.seams.part y → y=x := by
  have one (y) (hy : u ∈ G.seams.part y) : y = x := by
    by_contra hn
    have hh : G.seams.pos u ∈ G.seams.seam x y := by
      rw [← G.seams.intersection]
      exact ⟨u,⟨hx,hy⟩,rfl⟩
    have linked : G.pasting.Linked (G.seams.pos u) x y := hh.2
    obtain ⟨v,hv,w,_,hw⟩ := linked {x} rfl hn
    have hv' : v = x := hv
    subst v
    obtain ⟨d,_,_,he⟩ := G.mem_common.mp hw
    exact (h d).ne' (side_zero he)
  refine ⟨?_,one⟩
  rintro ⟨y,d,_,hy,he⟩
  rw [one y hy] at he
  exact (h d).ne' (side_zero he)

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.slot_unique
#print axioms GilbertPollak.Plane.Plans.slot_separate
#print axioms GilbertPollak.Plane.Plans.strict_inside

namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem coords (a b c z : ℂ) :
    area b c z • a + area c a z • b + area a b z • c =
      (area b c z + area c a z + area a b z) • z := by
  apply Complex.ext <;>
    simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

theorem side_of_zero {x : G.Index} {d : Fin 3} {z : ℂ} (h : z ∈ G.triangle x)
    (he : area (G.site x d) (G.site x (d+1)) z = 0) :
    z ∈ segment ℝ (G.site x d) (G.site x (d+1)) := by
  have hl := G.side_support x (d+1) h
  have hr := G.side_support x (d+2) h
  rw [show d+1+1 = d+2 by fin_cases d <;> rfl] at hl
  rw [show d+2+1 = d by fin_cases d <;> rfl] at hr
  have hc := coords (G.site x d) (G.site x (d+1)) (G.site x (d+2)) z
  have hp := G.cyclic x d
  rw [← Gap.split _ _ _ z, he,zero_add] at hp
  rw [he,zero_smul,add_zero,add_zero] at hc
  apply mem_segment_iff_div.mpr
  refine ⟨_,_,hl,hr,hp,?_⟩
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,hc,inv_smul_smul₀ hp.ne']

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.side_of_zero
