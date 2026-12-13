import Fill
import ObstacleLaw
import FrameEdge

/-!
A finite cap recipe for a contour interval, before any topological
realization. Distinct leaf occurrences are indexed by their places in
the boundary list, even if they have the same complex coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b s t u : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ}
  {R : Reciprocal a b P l} {p : ℕ → ℂ} {X Y : ℕ → ℤ}
  {i j : ℕ} {E : Rows.Edges}

theorem Layout.injOn (T : Layout u p X Y i j E a b P l) :
    Set.InjOn p (Set.Ioc i j) := by
  induction T with
  | tip =>
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ _
    omega
  | @fork i k j E F a b c d P Q l r h base L H apart bal pos il ir =>
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ eq
    rcases le_or_gt x k with h₁ | h₁ <;> rcases le_or_gt y k with h₂ | h₂
    · exact il ⟨hx,h₁⟩ ⟨hy,h₂⟩ eq
    · exact (disjoint_left.mp apart ((L.leaves _).mpr ⟨x,hx,h₁,rfl⟩)
        ((H.leaves _).mpr ⟨y,h₂,hy',eq.symm⟩)).elim
    · exact (disjoint_left.mp apart ((L.leaves _).mpr ⟨y,hy,h₂,eq.symm⟩)
        ((H.leaves _).mpr ⟨x,h₁,hx',rfl⟩)).elim
    · exact ir ⟨h₁,hx'⟩ ⟨h₂,hy'⟩ eq

theorem Reciprocal.sites_distinct (R : Reciprocal a b P l) (ha : a ∉ P) :
    Set.InjOn R.p (Set.Icc 0 R.n) := by
  rintro x ⟨_,hx⟩ y ⟨_,hy⟩ eq
  rcases Nat.eq_zero_or_pos x with rfl | ix <;> rcases Nat.eq_zero_or_pos y with rfl | iy
  · rfl
  · exact (ha ((R.layout.leaves a).mpr ⟨y,iy,hy,eq.symm.trans R.root⟩)).elim
  · exact (ha ((R.layout.leaves a).mpr ⟨x,ix,hx,eq.trans R.root⟩)).elim
  · exact R.layout.injOn ⟨ix,hx⟩ ⟨iy,hy⟩ eq

theorem Reciprocal.site_mem (R : Reciprocal a b P l) {i : ℕ} (hi : i ≤ R.n) :
    R.p i ∈ insert a P := by
  rw [← R.covers]
  exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))

/-- A nontrivial bank of a tree, traversed with the gap on the left. -/
def Gap.Bank (S : Set ℂ) (P : Finset ℂ) (s t : ℂ) : Prop :=
  ∃ (x : ℂ) (L : List ℂ), Trail S P s x L t ∧
    (∀ z ∈ (x::L).dropLast, z ∉ P) ∧ L ≠ []

structure Gap.Recipe (S : Set ℂ) (P : Finset ℂ) (s t : ℂ) where
  first : ℂ
  inner : List ℂ
  outside : List ℂ
  trail : Trail S P s first inner t
  junctions : ∀ z ∈ (first::inner).dropLast, z ∉ P
  fill : Fill P s first inner t outside
  marked : ∀ z ∈ outside, z ∈ P
  stop : (s::outside).getLast? = some t
  nonempty : outside ≠ []

theorem Embedded.fill_bank (T : Embedded u p X Y i j E a b P l S)
    (hs : s ∈ insert a P) (ht : t ∈ insert a P) (ne : s ≠ t)
    (h : Bank S (insert a P) s t) : Nonempty (Recipe S (insert a P) s t) := by
  obtain ⟨x,L,path,free,hn⟩ := h
  obtain ⟨hc,hm,hp⟩ := T.obstacle_laws
  have hf : ∃ K, Fill (insert a P) s x L t K := by
    cases path with
    | last => exact (hn rfl).elim
    | step _ corner tail =>
      exact fill_corner hc hp hm hs ht corner tail
        (fun z hz => free z (by rw [List.dropLast_cons_cons]; exact List.mem_cons.mpr (Or.inr hz)))
  obtain ⟨K,hK⟩ := hf
  obtain ⟨marks,last⟩ := hK.endpoints ht
  refine ⟨⟨x,L,K,path,free,hK,marks,last,?_⟩⟩
  rintro rfl
  exact ne (by simpa using last)

/-- Data needed from the elementary corner algorithm on all banks.
The first point of the bank is the last point of the corresponding
exposed arc, because the two orientations are opposite. -/
def Recipes (R : Reciprocal a b P l) (S : Set ℂ) : Prop :=
  ∀ i ≤ R.n, Nonempty (Recipe S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i))

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Reciprocal.sites_distinct
#print axioms GilbertPollak.Plane.Embedded.fill_bank
