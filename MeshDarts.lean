import MeshBase

/-!
Find the actual indexed triangles on the two sides of each interior
dart. For diagonals the numbering of one ear decomposition suffices.
Across a bank we use the gap label of the reversed bank and the
simplicity of the bank within that gap.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

private theorem face_of_dart {k m : ℕ} {L : List Gap.Face}
    (h : (k,m) ∈ Gap.darts L) :
    ∃ f ∈ L, (k,m) = (f.1,f.2.1) ∨ (k,m) = (f.2.1,f.2.2) ∨ (k,m) = (f.2.2,f.1) := by
  induction L with
  | nil => simp [Gap.darts] at h
  | cons f L ih =>
    have he : Gap.darts (f :: L) =
        (f.1,f.2.1) :: (f.2.1,f.2.2) :: (f.2.2,f.1) :: Gap.darts L := rfl
    rw [he, List.mem_cons, List.mem_cons, List.mem_cons] at h
    rcases h with h | h | h | h
    · exact ⟨f, by simp, .inl h⟩
    · exact ⟨f, by simp, .inr (.inl h)⟩
    · exact ⟨f, by simp, .inr (.inr h)⟩
    · obtain ⟨g, hg, hg'⟩ := ih h
      exact ⟨g, List.mem_cons.mpr (.inr hg), hg'⟩

/-- A dart in the list belongs to an actual numbered triangle. -/
theorem dart_exists (i : Fin (R.n+1)) (k m : ℕ) (h : (k,m) ∈ Gap.darts (G i).faces) :
    ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.slot x d = k ∧ G.slot x (d+1) = m := by
  obtain ⟨f, hf, he⟩ := face_of_dart h
  obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hf
  rcases he with he | he | he
  · exact ⟨⟨i,n⟩, 0, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · exact ⟨⟨i,n⟩, 1, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · exact ⟨⟨i,n⟩, 2, rfl, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- Each bank has a reversed partner in exactly one other gap. The
condition specifies a gap label, not a triangle occurrence. -/
def bankPairs : Prop :=
  ∀ x d, G.bank x d → ∃ j : Fin (R.n+1), j ≠ x.1 ∧
    (∃ (y : G.Index) (e : Fin 3), y.1 = j ∧ G.Match x y d e) ∧
    (∀ y e, G.Match x y d e → y.1 = j)

variable {x y : G.Index} {d e : Fin 3} {u : G.Point}

/-- A nonperimeter dart has a reversed dart in the very same gap. -/
theorem diagonal_mate (hb : ¬ G.bank x d) (ho : ¬ G.outside x d) :
    ∃ (y : G.Index) (e : Fin 3), x.1 = y.1 ∧ G.Match x y d e := by
  have hr : (G.slot x (d+1), G.slot x d) ∈ Gap.darts (G x.1).faces := by
    by_contra hn
    have hh := ((G x.1).incidence.2 _ _).mp ⟨G.dart x d, hn⟩
    rcases hh with ⟨_, he, hl⟩ | he
    · rcases lt_or_ge (G.slot x d) (G x.1).C.inner.length with hi | hi
      · exact hb (.inr ⟨hi, he⟩)
      · exact ho ⟨hi, he, hl⟩
    · exact hb (.inl he)
  obtain ⟨y, e, hy, h₁, h₂⟩ := G.dart_exists _ _ _ hr
  refine ⟨y, e, hy.symm, ?_, ?_, .inl ⟨hy.symm, h₂.symm, h₁.symm⟩⟩
  · unfold site; rw [hy, h₂]
  · unfold site; rw [hy, h₁]

theorem bank_slots (hb : G.bank x d) :
    G.bankSlot x.1 (G.slot x d) ∧ G.bankSlot x.1 (G.slot x (d+1)) := by
  unfold bankSlot
  rcases hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨.inl h₁, .inr (by omega)⟩
  · exact ⟨.inr h₁.le, .inr (by omega)⟩

private theorem slot_of_site (hs : G.Simple) (hi : x.1 = y.1)
    (hx : G.bankSlot x.1 (G.slot x d)) (hy : G.bankSlot y.1 (G.slot y e))
    (he : G.site x d = G.site y e) : G.slot x d = G.slot y e := by
  unfold site at he
  rw [hi] at he hx
  exact hs _ _ _ hx hy he

/-- Within the selected opposite gap, simplicity recovers the slot
numbers, and uniqueness of the ordered dart recovers the triangle. -/
theorem bank_only (hs : G.Simple) (hp : G.bankPairs) (hb : G.bank x d)
    (m : G.Match x y d e) : G.Only x d y := by
  obtain ⟨j, hj, _, hl⟩ := hp x d hb
  have other (v : G.Index) (f : Fin 3) (h : G.Match x v d f) : G.bank v f := by
    have hn : x.1 ≠ v.1 := by rw [hl v f h]; exact hj.symm
    exact (h.2.2.resolve_left (fun h' => hn h'.1)).2.2
  intro v f h
  have hi := (hl v f h).trans (hl y e m).symm
  obtain ⟨hv, hv'⟩ := G.bank_slots (other v f h)
  obtain ⟨hy, hy'⟩ := G.bank_slots (other y e m)
  exact G.same_index (d := f) (e := e) hi
    (G.slot_of_site hs hi hv hy (h.2.1.symm.trans m.2.1))
    (G.slot_of_site hs hi hv' hy' (h.1.symm.trans m.1))

/-- The nonexposed darts have a unique mate on both sides. -/
theorem mate (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3}
    (ho : ¬ G.outside x d) :
    ∃ y e, G.Match x y d e ∧ G.Only x d y ∧ G.Only y e x := by
  by_cases hb : G.bank x d
  · obtain ⟨j, hj, ⟨y, e, hy, m⟩, _⟩ := hp x d hb
    have hn : x.1 ≠ y.1 := by rw [hy]; exact hj.symm
    have hb' := (m.2.2.resolve_left (fun h => hn h.1)).2.2
    exact ⟨y, e, m, G.bank_only hs hp hb m, G.bank_only hs hp hb' (G.reverse m)⟩
  · obtain ⟨y, e, hi, m⟩ := G.diagonal_mate hb ho
    exact ⟨y, e, m, G.diagonal_only m hi, G.diagonal_only (G.reverse m) hi.symm⟩

theorem open_full (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3} {u : G.Point}
    (ho : ¬ G.outside x d)
    (hu : G.OpenSide x d u) : Nonempty (G.sheets.Tiling u Set.univ) := by
  obtain ⟨_, _, m, h, g⟩ := G.mate hs hp ho
  exact G.paired_full m h g hu.1 hu.2

private theorem opposite_next {w : G.Index} (h : G.Only x d y)
    (hu : G.OpenSide x d u) (hw : G.seams.pos u ∈ G.common x w) : w = y := by
  obtain ⟨f, g, m, hz⟩ := G.mem_common.mp hw
  have he := G.side_index hu.2 hz
  subst f
  exact h w g m

theorem opposite_side (m : G.Match x y d e) (hu : G.OpenSide x d u) : G.OpenSide y e u := by
  refine ⟨G.matched_mem m ⟨hu.1, openSegment_subset_segment ℝ _ _ hu.2⟩, ?_⟩
  rw [← m.1, ← m.2.1, openSegment_symm]
  exact hu.2

private theorem connection (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    G.pasting.Linked (G.seams.pos u) x y := by
  have h : G.seams.pos u ∈ G.seams.seam x y := by
    rw [← G.seams.intersection]
    exact ⟨u, ⟨hx,hy⟩, rfl⟩
  exact h.2

/-- At an open paired side the two indices exhaust all the incident
triangles, even if some projected tiles coincide. -/
theorem paired_indices (m : G.Match x y d e) (h : G.Only x d y) (g : G.Only y e x)
    (hx : G.OpenSide x d u) (w : G.Index) (hw : u ∈ G.seams.part w) :
    w = x ∨ w = y := by
  by_contra hn
  have hout : w ∉ ({x,y} : Set G.Index) := by simpa using hn
  obtain ⟨v,hv,k,hk,hp⟩ := G.connection hx.1 hw {x,y} (mem_insert _ _) hout
  apply hk
  rcases mem_insert_iff.mp hv with he | he
  · subst v
    rw [G.opposite_next h hx hp]
    simp
  · have eq : v = y := he
    subst v
    rw [G.opposite_next g (G.opposite_side m hx) hp]
    simp

theorem open_inside (hs : G.Simple) (hp : G.bankPairs) {x : G.Index} {d : Fin 3} {u : G.Point}
    (ho : ¬ G.outside x d)
    (hu : G.OpenSide x d u) : G.inside u := by
  obtain ⟨y, e, m, h, g⟩ := G.mate hs hp ho
  rintro ⟨w, f, hout, hw⟩
  rcases G.paired_indices m h g hu w hw.1 with h' | h'
  · subst w
    have eq := G.side_index hu.2 hw.2
    subst f
    exact ho hout
  · subst w
    have eq := G.side_index (G.opposite_side m hu).2 hw.2
    subst f
    exact G.outside_free hout x d (G.reverse m)

theorem open_match (hs : G.Simple) (hp : G.bankPairs) (ne : x ≠ y)
    (hx : G.OpenSide x d u) (hy : u ∈ G.seams.part y) :
    ∃ e, G.Match x y d e := by
  have ho : ¬ G.outside x d := fun h => ne (G.exposed_single h hx.1 hx.2 hy).symm
  obtain ⟨z, e, m, h, g⟩ := G.mate hs hp ho
  have he := (G.paired_indices m h g hx y hy).resolve_left ne.symm
  subst z
  exact ⟨e, m⟩

private theorem contact_side (ne : x ≠ y) (hx : u ∈ G.seams.part x)
    (hy : u ∈ G.seams.part y) : (∃ d, G.corner x d = u) ∨ ∃ d, G.OpenSide x d u := by
  obtain ⟨v,hv,w,_,hw⟩ := G.connection hx hy {x} rfl ne.symm
  have hv' : v = x := hv
  subst v
  obtain ⟨d, _, _, he⟩ := G.mem_common.mp hw
  rw [← insert_endpoints_openSegment] at he
  rcases he with he | he | he
  · left
    exact ⟨d, G.seams.injective x (G.corner_mem _ _) hx (Eq.symm he)⟩
  · left
    exact ⟨d+1, G.seams.injective x (G.corner_mem _ _) hx (Eq.symm he)⟩
  · exact .inr ⟨d, hx, he⟩

/-- A common intrinsic point of two distinct triangles is a corner
of both or lies on an open side matched directly between them. -/
theorem contact_cases (hs : G.Simple) (hp : G.bankPairs) {x y : G.Index} {u : G.Point}
    (ne : x ≠ y)
    (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    (∃ d e, G.corner x d = u ∧ G.corner y e = u) ∨
      ∃ d e, G.OpenSide x d u ∧ G.Match x y d e := by
  rcases G.contact_side ne hx hy with ⟨d, hd⟩ | ⟨d, hd⟩
  · rcases G.contact_side ne.symm hy hx with ⟨e, he⟩ | ⟨e, he⟩
    · exact .inl ⟨d, e, hd, he⟩
    · obtain ⟨f, m⟩ := G.open_match hs hp ne.symm he hx
      exact .inr ⟨f, e, G.opposite_side m he, G.reverse m⟩
  · obtain ⟨e, m⟩ := G.open_match hs hp ne hd hy
    exact .inr ⟨d, e, hd, m⟩

end GilbertPollak.Plane.Plans

#print axioms GilbertPollak.Plane.Plans.dart_exists
#print axioms GilbertPollak.Plane.Plans.diagonal_mate
#print axioms GilbertPollak.Plane.Plans.mate
#print axioms GilbertPollak.Plane.Plans.open_full
#print axioms GilbertPollak.Plane.Plans.paired_indices
#print axioms GilbertPollak.Plane.Plans.open_inside
#print axioms GilbertPollak.Plane.Plans.contact_cases
