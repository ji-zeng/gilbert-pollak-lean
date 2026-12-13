import Pieces
import Envelope
import FiniteChords
import Ends
import Crossing
import AffineFace

/-!
The convex envelope in an intrinsic atlas. First prove that the entire
nonaffine locus is a finite collection of disjoint open straight chords.
Then given a cut of the surface along those chords, construct the affine
pieces and produce the two line sweeps and the length bound.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Finset
open scoped Classical

namespace Atlas
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- The region excluded from all open affine faces. -/
def singular (u : D → ℝ) : Set D := {x | A.inside x ∧ ¬ A.AffineAt u x}

def creases (u : D → ℝ) (M : Finset D) : Set (Set D) :=
  {S | ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo ∈ M ∧ L.move L.hi ∈ M ∧ S = L.move '' Set.Ioo L.lo L.hi ∧
    A.AlongAffine u L ∧ S ⊆ A.singular u}

theorem finite_creases (M : Finset D) (sector : A.FiniteSectors M) (u : D → ℝ) :
    (A.creases u M).Finite := by
  apply (A.finite_chords M sector).subset
  rintro S ⟨x,v,hv,L,hl,hr,he,_⟩
  exact ⟨x,v,hv,L,hl,hr,he⟩

theorem disjoint_creases {g u : D → ℝ} (h : A.Greatest g u) (M : Finset D) :
    (A.creases u M).PairwiseDisjoint id := by
  rintro S ⟨x,v,hv,L,_,_,rfl,hl,hs⟩ T ⟨y,w,hw,K,_,_,rfl,hk,_⟩ hne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  exact hne (A.no_cross h hv hw hl hk (hs hz).2 hz hz')

theorem all_creases [CompactSpace D] {g u : D → ℝ} (h : A.Greatest g u) (M : Finset D)
    (side : A.StraightSides g M) : ⋃₀ A.creases u M = A.singular u := by
  ext x
  constructor
  · rintro ⟨S,⟨_,_,_,_,_,_,_,_,hs⟩,hx⟩
    exact hs hx
  · rintro ⟨hi,ha⟩
    obtain ⟨v,hv,L,m,hl,hr,hf⟩ := A.marked_crease h M side x hi ha
    refine ⟨L.move '' Set.Ioo L.lo L.hi,
      ⟨x,v,hv,L,hl,hr,rfl,⟨m,fun t ht => (hf t ht).1⟩,?_⟩,0,L.bounds,L.origin⟩
    rintro z ⟨t,ht,rfl⟩
    exact ⟨L.interior t ht.1 ht.2,(hf t ht).2⟩

theorem envelope_chords [CompactSpace D] (M : Finset D)
    (radial : A.Radial) (sector : A.FiniteSectors M) {g : D → ℝ}
    (old : A.ConvexHeight g) (side : A.StraightSides g M) :
    ∃ (u : D → ℝ) (F : Set (Set D)), A.Greatest g u ∧ F.Finite ∧
      F ⊆ A.chordSets M ∧ F.PairwiseDisjoint id ∧ ⋃₀ F = A.singular u := by
  obtain ⟨u,h⟩ := A.greatest_exists radial old
  refine ⟨u,A.creases u M,h,A.finite_creases M sector u,?_,
    A.disjoint_creases h M,A.all_creases h M side⟩
  rintro S ⟨x,v,hv,L,hl,hr,he,_⟩
  exact ⟨x,v,hv,L,hl,hr,he⟩

end Atlas

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {V I : Type} {M : Finset D} {rim : Rim B M}

theorem Cut.planes_exist {u : D → ℝ} (h : A.Greatest B.old u)
    (J : Cut rim (A.singular u) V I) : Nonempty (J.Planes u) := by
  have H (f : V) : ∃ x y c : ℝ, (∀ z ∈ closure (J.cell f),
        u z = form R.u x y (A.dev z) + c) ∧
      ∀ j, J.G.exterior f j → x = (R.X j : ℝ) ∧ y = (R.Y j : ℝ) ∧
        ∀ z, B.gap j z → B.old z = form R.u x y (A.dev z) + c := by
    by_cases ext : ∃ i, J.G.exterior f i
    · obtain ⟨i,hi⟩ := ext
      obtain ⟨c,hc⟩ := B.old_affine i
      obtain ⟨_,empty,only⟩ := J.outer f i hi
      refine ⟨R.X i,R.Y i,c,by simp [empty],?_⟩
      intro j hj
      have eq := only j (J.outer f j hj).1
      subst j
      exact ⟨rfl,rfl,hc⟩
    · have ha : ∀ z ∈ J.cell f, A.AffineAt u z := by
        intro z hz
        by_contra hn
        exact J.avoids f z hz ⟨J.inward f z hz,hn⟩
      obtain ⟨x,y,c,hc⟩ := A.affine_face h.1.1 R.hu _ (J.op f) (J.connected f) (J.inward f) ha
      exact ⟨x,y,c,hc,fun j hj => (ext ⟨j,hj⟩).elim⟩
  choose x y c prop using H
  exact ⟨⟨x,y,c,fun f => (prop f).1,fun f => (prop f).2⟩⟩

/-- A purely geometric cutting property. It is required for every finite
family of pairwise disjoint open marked chords. No height function occurs
in this property. -/
def Rim.Cutting (rim : Rim B M) : Prop :=
  ∀ F : Set (Set D), F.Finite → F ⊆ A.chordSets M → F.PairwiseDisjoint id →
    ∃ V I : Type, Nonempty (Cut rim (⋃₀ F) V I)

/-- Physical surface facts used by the proof. -/
structure Capped (R : Reciprocal a b P l) (A : Atlas D) where
  banks : Banks R A
  marks : Finset D
  rim : Rim banks marks
  sectors : banks.Sectors
  radial : A.Radial
  finite : A.FiniteSectors marks
  sides : A.StraightSides banks.old marks
  cutting : rim.Cutting

theorem Capped.data [CompactSpace D] (C : Capped R A) :
    HasPhysicalData (insert a P) R := by
  obtain ⟨u,F,h,fin,sub,disj,he⟩ := A.envelope_chords C.marks C.radial C.finite
    C.banks.old_convex C.sides
  obtain ⟨V,I,⟨J⟩⟩ := C.cutting F fin sub disj
  rw [he] at J
  obtain ⟨planes⟩ := Cut.planes_exist h J
  exact planes.data h C.sectors

theorem Capped.bound [CompactSpace D] (C : Capped R A) :
    rho * mst (insert a P) ≤ l :=
  of_physical_data R C.data

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Atlas.envelope_chords
#print axioms GilbertPollak.Plane.Cut.planes_exist
#print axioms GilbertPollak.Plane.Capped.data
#print axioms GilbertPollak.Plane.Capped.bound
