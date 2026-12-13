import Main
import TopModel
import SheetMetric
import Shell
import Fan

/-!
A topological form of the surface construction. The surface only needs
to be Hausdorff and connected. There is no metric to supply, and we
can check the interior by assembling convex tiles on connected overlaps.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type}
  {R : Reciprocal a b P l} {S : Set ℂ}

def TopModel.Shelled [TopologicalSpace D] (H : TopModel R D) : Prop :=
  Shell (fun x : {x | H.inside x} => H.p x) Set.univ

theorem TopModel.realize [t : TopologicalSpace D] [T2Space D] [ConnectedSpace D]
    (H : TopModel R D) (hs : H.Shelled) : HasCap R := by
  obtain ⟨m,he,_,straight⟩ := sheet_metric H.p H.continuous H.tiles H.fin H.cover
    (fun T ht => ⟨(H.tile T ht).1,(H.tile T ht).2.1,(H.tile T ht).2.2.1⟩)
  subst t
  let _ := m
  have hc : IsPreconnected {x | H.inside x} := by
    have hu := (show Shell _ _ from hs).connected.isPreconnected
    exact isPreconnected_iff_preconnectedSpace.mpr (preconnectedSpace_iff_univ.mpr hu)
  exact H.cap straight (sheet_ray H.p straight) hc (Shell.lift hs)

def HasModel (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (_ : ConnectedSpace D)
    (H : TopModel R D), H.Shelled

theorem HasModel.hasCap (model : HasModel R) : HasCap R := by
  obtain ⟨_,_,_,_,H,hs⟩ := model
  exact H.realize hs

/-- An explicit finite positive triangulation in every gap. The angular
certificates refer to bank occurrences, not to arbitrary points of the
developed plane. -/
def Triangulated (R : Reciprocal a b P l) (S : Set ℂ) : Prop :=
  ∀ i ≤ R.n,
    let s := R.p (Network.nextMark R.n i)
    let t := R.p i
    ∃ (C : Recipe S (insert a P) s t)
      (T : Triangulation (insert a P) s C.first C.inner t C.outside),
      BankFans s C.first C.inner T.incident

theorem Recipes.triangulated (h : Recipes R S) : Triangulated R S := by
  intro i hi
  obtain ⟨C⟩ := h i hi
  obtain ⟨T,ht⟩ := C.fill.fans C.trail
  exact ⟨C,T,ht⟩

theorem Reciprocal.triangulated (R : Reciprocal a b P l)
    (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) : Triangulated R S :=
  (R.recipes T many).triangulated

/-- Open construction step. Realize the finite triangulations along
the bank paths, giving different copies to distinct exposed occurrences. -/
def RealizationLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Triangulated R S → HasModel R

theorem gilbert_pollak_of_realization (realize : RealizationLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T := by
  apply gilbert_pollak_of_embedded
  rintro a b P l R ha hm ⟨S,tree⟩
  exact (realize a b P l R S ha hm tree (R.triangulated tree hm)).hasCap

theorem realization_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Triangulated R S ∧ ¬ HasModel R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,⟨S,tree⟩,absent⟩ := embedded_obstruction h
  exact ⟨T,a,b,R,S,prime,ha,hm,fail,tree,R.triangulated tree (by rwa [insert_erase ha]),
    fun model => absent model.hasCap⟩

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.TopModel.realize
#print axioms GilbertPollak.Plane.Reciprocal.triangulated
#print axioms GilbertPollak.Plane.gilbert_pollak_of_realization
#print axioms GilbertPollak.Plane.realization_obstruction

/-! The global shell condition follows from gluing individual gaps
along their tree edges. The reciprocal triangulation supplies the
order. We use only connectedness at each common edge and a common
point of the three gaps at each fork. -/
namespace GilbertPollak.Plane
open Rows Set
variable {X : Type} [TopologicalSpace X] {p : X → ℂ}
  {i j : ℕ} {E : Edges} {D : Weight}

def band (B : ℕ → Set X) (i j : ℕ) : Set X :=
  {x | ∃ k, i ≤ k ∧ k ≤ j ∧ x ∈ B k}

omit [TopologicalSpace X] in
theorem band_union (B : ℕ → Set X) {k : ℕ} (h : i ≤ k) (g : k ≤ j) :
    band B i j = band B i k ∪ band B k j := by
  ext x
  constructor
  · rintro ⟨q,hq,hq',hx⟩
    exact (le_total q k).elim (fun h => Or.inl ⟨q,hq,h,hx⟩)
      (fun h => Or.inr ⟨q,h,hq',hx⟩)
  · rintro (⟨q,hq,hq',hx⟩ | ⟨q,hq,hq',hx⟩)
    · exact ⟨q,hq,hq'.trans g,hx⟩
    · exact ⟨q,h.trans hq,hq',hx⟩

private theorem disk_base (h : Disk D i j E) : E i j := by
  cases h with
  | side => exact ⟨rfl,rfl⟩
  | split => exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem Shell.assemble (B : ℕ → Set X) (disk : Disk D i j E)
    (caps : ∀ s, i ≤ s → s ≤ j → Shell p (B s))
    (meet : ∀ s t, i ≤ s → s < t → t ≤ j → (B s ∩ B t).Nonempty → E s t)
    (edges : ∀ s t, E s t → IsConnected (B s ∩ B t))
    (corners : ∀ s t u, E s t → E t u → E s u → (B t ∩ (B s ∩ B u)).Nonempty) :
    Shell p (band B i j) := by
  induction disk with
  | side i =>
    have h : band B i (i+1) = B i ∪ B (i+1) := by
      ext x
      constructor
      · rintro ⟨s,hs,hs',hx⟩
        rcases show s = i ∨ s = i+1 by omega with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx|hx)
        · exact ⟨i,le_rfl,by omega,hx⟩
        · exact ⟨i+1,by omega,le_rfl,hx⟩
    rw [h]
    exact .join (caps i le_rfl (by omega)) (caps _ (by omega) le_rfl)
      (edges _ _ ⟨rfl,rfl⟩)
  | @split i k j E F l r _ ih ir =>
    have hik := l.lt
    have hkj := r.lt
    have lm (s t : ℕ) (hs : i ≤ s) (st : s < t) (ht : t ≤ k) (hx : (B s ∩ B t).Nonempty) :
        E s t := by
      rcases meet s t hs st (by omega) hx with h|h|⟨_,h⟩
      · exact h
      · have := r.bounds h
        omega
      · omega
    have rm (s t : ℕ) (hs : k ≤ s) (st : s < t) (ht : t ≤ j) (hx : (B s ∩ B t).Nonempty) :
        F s t := by
      rcases meet s t (by omega) st ht hx with h|h|⟨h,_⟩
      · have := l.bounds h
        omega
      · exact h
      · omega
    have left := ih (fun s a b => caps s a (by omega)) lm
      (fun s t h => edges s t (Or.inl h))
      (fun s t u a b c => corners s t u (Or.inl a) (Or.inl b) (Or.inl c))
    have right := ir (fun s a b => caps s (by omega) b) rm
      (fun s t h => edges s t (Or.inr (Or.inl h)))
      (fun s t u a b c => corners s t u (Or.inr (Or.inl a)) (Or.inr (Or.inl b))
        (Or.inr (Or.inl c)))
    rw [band_union B hik.le hkj.le]
    apply left.join right
    have eq : band B i k ∩ band B k j = B k ∪ (B i ∩ B j) := by
      ext x
      constructor
      · rintro ⟨⟨s,hs,hs',hx⟩,⟨t,ht,ht',hy⟩⟩
        rcases hs'.eq_or_lt with rfl | h₁
        · exact Or.inl hx
        rcases ht.eq_or_lt with rfl | h₂
        · exact Or.inl hy
        rcases meet s t hs (by omega) ht' ⟨x,hx,hy⟩ with e|e|⟨rfl,rfl⟩
        · have := l.bounds e
          omega
        · have := r.bounds e
          omega
        · exact Or.inr ⟨hx,hy⟩
      · rintro (hx|⟨hx,hy⟩)
        · exact ⟨⟨k,hik.le,le_rfl,hx⟩,⟨k,le_rfl,hkj.le,hx⟩⟩
        · exact ⟨⟨i,le_rfl,hik.le,hx⟩,⟨j,hkj.le,le_rfl,hy⟩⟩
    rw [eq]
    have base := edges i j (Or.inr (Or.inr ⟨rfl,rfl⟩))
    apply IsConnected.union _ (caps k hik.le hkj.le).connected base
    exact corners i k j (Or.inl (disk_base l)) (Or.inr (Or.inl (disk_base r)))
      (Or.inr (Or.inr ⟨rfl,rfl⟩))

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Shell.assemble

namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [TopologicalSpace D]
  {R : Reciprocal a b P l}

namespace TopModel
variable (H : TopModel R D)

/-- The part of a gap that is in the open surface. -/
def piece (i : ℕ) : Set {x | H.inside x} := {z | H.gap i z.val}

/-- Finite gluing conditions. In a cap the triangles are attached in
the order of the recursion. Neighboring caps share their common bank
edge, and the three caps at a fork meet at the junction. -/
structure Joined : Prop where
  piecewise : ∀ i ≤ R.n, Shell (fun x : {x | H.inside x} => H.p x) (H.piece i)
  shared : ∀ i j, R.E i j → IsConnected (H.piece i ∩ H.piece j)
  fork : ∀ i k j, R.E i k → R.E k j → R.E i j →
    (H.piece k ∩ (H.piece i ∩ H.piece j)).Nonempty

theorem shelled (j : H.Joined) : H.Shelled := by
  have full : band H.piece 0 R.n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T,ht,hx⟩ := H.cover x.val
    obtain ⟨i,hi⟩ := (H.tile T ht).2.2.2
    exact ⟨i,Nat.zero_le _,H.finite i x.val (hi _ hx),hi _ hx⟩
  unfold Shelled
  rw [← full]
  apply Shell.assemble H.piece R.disk (fun s _ hs => j.piecewise s hs) _ j.shared j.fork
  rintro i k _ hik _ ⟨x,hi,hk⟩
  rcases H.meet i k x hi hk with he|he|he
  · exact (hik.ne he).elim
  · exact he
  · exact (hik.asymm (R.disk.bounds he).2.1).elim

theorem connected_inside (j : H.Joined) : IsConnected {x | H.inside x} := by
  have hi := (show Shell _ _ from H.shelled j).connected
  exact isConnected_iff_connectedSpace.mpr (connectedSpace_iff_univ.mpr hi)

end TopModel

def HasJoinedModel (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (H : TopModel R D), H.Joined

theorem HasJoinedModel.model (h : HasJoinedModel R) : HasModel R := by
  obtain ⟨D,t,t2,H,j⟩ := h
  exact ⟨D,t,t2,H.connected (H.connected_inside j),H,H.shelled j⟩

/-- Sufficient local gluing lemma. It asks for no global topological
classification, numerical inequality, or analytic property of a height. -/
def LocalGluingLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Triangulated R S → HasJoinedModel R

theorem gilbert_pollak_of_local_gluing (glue : LocalGluingLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_realization
    (fun a b P l R S ha hm he ht => (glue a b P l R S ha hm he ht).model)

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.TopModel.shelled
#print axioms GilbertPollak.Plane.gilbert_pollak_of_local_gluing
