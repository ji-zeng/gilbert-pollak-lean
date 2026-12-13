import GluedSides

/-! The canonical vertices, sides and interior of the pasted triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

theorem site_tile (x : G.Index) (d : Fin 3) : G.site x d ∈ G.seams.seam x x := by
  rw [show G.seams.seam x x = G.triangle x from G.pasting.glued_tile x]
  exact subset_convexHull ℝ _ (mem_range_self d)

def corner (x : G.Index) (d : Fin 3) := G.seams.lift x (G.site x d) (G.site_tile x d)

theorem corner_mem (x : G.Index) (d : Fin 3) : G.corner x d ∈ G.seams.part x :=
  G.seams.mem _ _ _

@[simp] theorem corner_pos (x : G.Index) (d : Fin 3) :
    G.seams.pos (G.corner x d) = G.site x d := rfl

def Slot (i : Fin (R.n + 1)) (k : ℕ) (u : G.Point) : Prop :=
  ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.slot x d = k ∧ G.corner x d = u

def OpenSide (x : G.Index) (d : Fin 3) (u : G.Point) : Prop :=
  u ∈ G.seams.part x ∧ G.seams.pos u ∈ openSegment ℝ (G.site x d) (G.site x (d+1))

def ClosedSide (x : G.Index) (d : Fin 3) (u : G.Point) : Prop :=
  u ∈ G.seams.part x ∧ G.seams.pos u ∈ segment ℝ (G.site x d) (G.site x (d+1))

def inside (u : G.Point) : Prop := ¬ ∃ x d, G.outside x d ∧ G.ClosedSide x d u

def bankSlot (i : Fin (R.n+1)) (k : ℕ) := k = (G i).last ∨ k ≤ (G i).C.inner.length

/-- Order and distinctness of the tree vertices within any individual bank. -/
def Simple : Prop := ∀ i k m, G.bankSlot i k → G.bankSlot i m →
    (G i).pos k = (G i).pos m → k = m

/-- Equality of vertices sharing a slot and no unintended identifications
of slots. Different gaps can only share bank vertices. -/
structure Regular : Prop where
  exists_slot : ∀ i k, k ≤ (G i).last → ∃ u, G.Slot i k u
  agree : ∀ {i k u v}, G.Slot i k u → G.Slot i k v → u = v
  unique : ∀ {i k m u}, G.Slot i k u → G.Slot i m u → k = m
  separate : ∀ {i j k m u}, i ≠ j → G.Slot i k u → G.Slot j m u → G.bankSlot i k
  across : ∀ {i j k m u v}, G.Slot i k u → G.Slot j m v →
    G.bankSlot i k → G.bankSlot j m → (G i).pos k = (G j).pos m → u = v

theorem slot_pos {i k u} (h : G.Slot i k u) : G.seams.pos u = (G i).pos k := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := h
  rfl

theorem slot_gap {i k u} (h : G.Slot i k u) : G.gap i.val u := by
  obtain ⟨x,d,rfl,rfl,rfl⟩ := h
  exact ⟨x,rfl,G.corner_mem x d⟩

theorem at_slot (x : G.Index) (d : Fin 3) : G.Slot x.1 (G.slot x d) (G.corner x d) :=
  ⟨x,d,rfl,rfl,rfl⟩

theorem slot_le (x : G.Index) (d : Fin 3) : G.slot x d ≤ (G x.1).last := by
  exact ((G x.1).ears.limits _ _ (G.dart x d)).2.1

theorem matched_mem {x y : G.Index} {d e : Fin 3} {u : G.Point} (m : G.Match x y d e)
    (hu : G.ClosedSide x d u) : u ∈ G.seams.part y := by
  change y ∈ u.val.2
  rw [G.seams.incident hu.1]
  exact G.pasting.glued_pair (G.mem_common.mpr ⟨d,e,m,hu.2⟩)

theorem matched_corner {x y : G.Index} {d e : Fin 3} (m : G.Match x y d e) :
    G.corner x d = G.corner y (e+1) :=
  G.seams.injective y (G.matched_mem m ⟨G.corner_mem _ _,left_mem_segment ℝ _ _⟩)
    (G.corner_mem _ _) m.1

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.matched_corner
