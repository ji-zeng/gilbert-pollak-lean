import Wall

/-!
Removing finitely many open chords from the interior of a flat disk.
The lift of the closed parameter interval is compact, and its endpoints
lie on the boundary. All arguments take place in the intrinsic metric.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

variable {D E : Type*} [MetricSpace D] {A : Atlas D}

def remainder (A : Atlas D) (S : E → Set D) : Set D :=
  {x | A.inside x} \ (⋃ e, S e)

theorem wall_nonempty {T : Set D} {a b : D} (wall : A.Wall T a b) : T.Nonempty := by
  obtain ⟨x, v, _, L, _, _, rfl⟩ := wall
  exact ⟨L.move 0, 0, L.bounds, rfl⟩

theorem wall_ends {T : Set D} {a b : D} (wall : A.Wall T a b) :
    ¬ A.inside a ∧ ¬ A.inside b := by
  obtain ⟨x, v, _, L, rfl, rfl, _⟩ := wall
  exact L.ends

/-- Adjoining the two endpoints gives exactly the image of the closed
parameter interval, even if the development has overlapping sheets. -/
theorem wall_compact {T : Set D} {a b : D} (wall : A.Wall T a b) :
    IsCompact (insert a (insert b T)) := by
  obtain ⟨x, v, _, L, rfl, rfl, rfl⟩ := wall
  have hc : ContinuousOn L.move (Icc L.lo L.hi) := by
    apply Metric.continuousOn_iff.mpr
    intro s hs ε hε
    refine ⟨ε, hε, ?_⟩
    intro t ht hts
    rw [Real.dist_eq] at hts
    exact (L.length t ht s hs).trans_lt hts
  have hle : L.lo ≤ L.hi := (L.bounds.1.trans L.bounds.2).le
  have he : insert (L.move L.lo) (insert (L.move L.hi) (L.move '' Ioo L.lo L.hi)) =
      L.move '' Icc L.lo L.hi := by
    ext z
    simp only [mem_insert_iff, mem_image, mem_Ioo, mem_Icc]
    constructor
    · rintro (rfl | rfl | ⟨t, ⟨ht, ht'⟩, rfl⟩)
      · exact ⟨_, ⟨le_rfl, hle⟩, rfl⟩
      · exact ⟨_, ⟨hle, le_rfl⟩, rfl⟩
      · exact ⟨t, ⟨ht.le, ht'.le⟩, rfl⟩
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      rcases ht.eq_or_lt with h | h
      · exact Or.inl (congrArg L.move h.symm)
      rcases ht'.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl (congrArg L.move h'))
      exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)
  rw [he]
  exact isCompact_Icc.image_of_continuousOn hc

variable [Fintype E] {S : E → Set D} {p q : E → D}

private theorem closed_family (walls : ∀ e, A.Wall (S e) (p e) (q e)) :
    IsClosed (⋃ e, insert (p e) (insert (q e) (S e))) :=
  isClosed_iUnion_of_finite fun e => (wall_compact (walls e)).isClosed

theorem remainder_open (walls : ∀ e, A.Wall (S e) (p e) (q e)) :
    IsOpen (A.remainder S) := by
  have he : A.remainder S =
      {x | A.inside x} \ (⋃ e, insert (p e) (insert (q e) (S e))) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro hm
      obtain ⟨e, he⟩ := mem_iUnion.mp hm
      simp only [mem_insert_iff] at he
      rcases he with rfl | rfl | he
      · exact (wall_ends (walls e)).1 hx
      · exact (wall_ends (walls e)).2 hx
      · exact h (mem_iUnion.mpr ⟨e, he⟩)
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro hm
      obtain ⟨e, he⟩ := mem_iUnion.mp hm
      exact h (mem_iUnion.mpr ⟨e, mem_insert_of_mem _ (mem_insert_of_mem _ he)⟩)
  rw [he]
  exact A.interior_open.sdiff (closed_family walls)

/-- Restore one wall by omitting it from the finite family. Its entire
open chord is then contained in the resulting open set. -/
theorem remainder_around (walls : ∀ e, A.Wall (S e) (p e) (q e))
    (dis : Pairwise (fun i j => Disjoint (S i) (S j))) (e : E) :
    A.Around (A.remainder S) (S e) := by
  classical
  refine ⟨remainder_open walls, fun _ h => h.1, disjoint_left.mpr ?_, ?_⟩
  · intro x hx he
    exact hx.2 (mem_iUnion.mpr ⟨e, he⟩)
  let U := A.remainder (fun j : {i // i ≠ e} => S j.val)
  have ho : IsOpen U :=
    remainder_open (p := fun j => p j.val) (q := fun j => q j.val)
      (fun j => walls j.val)
  have hs : U ⊆ A.remainder S ∪ S e := by
    intro x hx
    by_cases h : x ∈ S e
    · exact Or.inr h
    refine Or.inl ⟨hx.1, ?_⟩
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hne : i ≠ e := fun he => h (he ▸ hi)
    exact hx.2 (mem_iUnion.mpr ⟨⟨i, hne⟩, hi⟩)
  refine subset_trans ?_ (interior_maximal hs ho)
  intro x hx
  refine ⟨A.wall_inside (walls e) hx, ?_⟩
  intro hm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  exact disjoint_left.mp (dis j.property) hj hx

/-- A boundary point other than a chord endpoint has a neighborhood
whose interior points all avoid the chords. -/
theorem remainder_side (walls : ∀ e, A.Wall (S e) (p e) (q e))
    {z : D} (h : ¬ A.inside z) (hp : ∀ e, z ≠ p e) (hq : ∀ e, z ≠ q e) :
    ∃ r > 0, ∀ w ∈ Metric.ball z r, A.inside w → w ∈ A.remainder S := by
  have hz : z ∈ (⋃ e, insert (p e) (insert (q e) (S e)))ᶜ := by
    intro hm
    obtain ⟨e, he⟩ := mem_iUnion.mp hm
    simp only [mem_insert_iff] at he
    rcases he with he | he | he
    · exact hp e he
    · exact hq e he
    · exact h (A.wall_inside (walls e) he)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (closed_family walls).isOpen_compl z hz
  refine ⟨r, hr, ?_⟩
  intro w hw hi
  refine ⟨hi, ?_⟩
  intro hm
  obtain ⟨e, he⟩ := mem_iUnion.mp hm
  exact hball hw (mem_iUnion.mpr ⟨e, mem_insert_of_mem _ (mem_insert_of_mem _ he)⟩)

end GilbertPollak.Plane.Atlas

#print axioms GilbertPollak.Plane.Atlas.wall_nonempty
#print axioms GilbertPollak.Plane.Atlas.wall_compact
#print axioms GilbertPollak.Plane.Atlas.remainder_open
#print axioms GilbertPollak.Plane.Atlas.remainder_around
#print axioms GilbertPollak.Plane.Atlas.remainder_side
