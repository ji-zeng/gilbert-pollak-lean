import Sheets
import Fan

/-! Gluing by equality of planar coordinates on prescribed common faces. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set
open scoped Classical

/-- The diagonal entries are the closed tiles. Off-diagonal entries
prescribe which points of equally developed tiles are identified. The
relation is transitive at each developed point. -/
structure Identification (ι : Type) where
  seam : ι → ι → Set ℂ
  symm : ∀ i j z, z ∈ seam i j → z ∈ seam j i
  trans : ∀ i j k z, z ∈ seam i j → z ∈ seam j k → z ∈ seam i k
  closed : ∀ i j, IsClosed (seam i j)
  compact : ∀ i, IsCompact (seam i i)
  convex : ∀ i, Convex ℝ (seam i i)

namespace Identification
variable {ι : Type} (G : Identification ι)

/-- Store the exact class of incident tiles together with the coordinate.
This records multiple sheets without assuming any global injectivity. -/
def Point := {q : ℂ × Set ι // ∃ i, q.1 ∈ G.seam i i ∧ q.2 = {j | q.1 ∈ G.seam i j}}

def pos (x : G.Point) : ℂ := x.val.1
def part (i : ι) : Set G.Point := {x | i ∈ x.val.2}

def lift (i : ι) (z : ℂ) (h : z ∈ G.seam i i) : G.Point :=
  ⟨(z,{j | z ∈ G.seam i j}),i,h,rfl⟩

theorem mem (i : ι) (z : ℂ) (h : z ∈ G.seam i i) : G.lift i z h ∈ G.part i := h

theorem cover (x : G.Point) : ∃ i, x ∈ G.part i := by
  obtain ⟨i,hi,he⟩ := x.property
  exact ⟨i,show i ∈ x.val.2 by rw [he]; exact hi⟩

theorem incident {i : ι} {x : G.Point} (hi : x ∈ G.part i) :
    x.val.2 = {j | G.pos x ∈ G.seam i j} := by
  obtain ⟨k,_,he⟩ := x.property
  change i ∈ x.val.2 at hi
  rw [he] at hi ⊢
  ext j
  exact ⟨fun h => G.trans _ _ _ _ (G.symm _ _ _ hi) h,fun h => G.trans _ _ _ _ hi h⟩

theorem intersection (i j : ι) : G.pos '' (G.part i ∩ G.part j) = G.seam i j := by
  ext z
  constructor
  · rintro ⟨x,⟨hi,hj⟩,rfl⟩
    change j ∈ x.val.2 at hj
    rw [G.incident hi] at hj
    exact hj
  · intro h
    have hi := G.trans _ _ _ _ h (G.symm _ _ _ h)
    exact ⟨G.lift i z hi,⟨G.mem i z hi,h⟩,rfl⟩

theorem image (i : ι) : G.pos '' G.part i = G.seam i i := by
  simpa only [inter_self] using G.intersection i i

theorem injective (i : ι) : InjOn G.pos (G.part i) := by
  intro x hx y hy he
  apply Subtype.ext
  exact Prod.ext he (by rw [G.incident hx,G.incident hy,he])

theorem equal_iff {i j : ι} {z : ℂ} (hi : z ∈ G.seam i i) (hj : z ∈ G.seam j j) :
    G.lift i z hi = G.lift j z hj ↔ z ∈ G.seam i j := by
  constructor
  · intro he
    have h := G.mem j z hj
    rw [← he] at h
    exact h
  · intro h
    exact G.injective j h (G.mem j z hj) rfl

variable [Finite ι]

def sheets : Sheets G.Point where
  p := G.pos
  tiles := range G.part
  fin := finite_range _
  cover := by
    intro x
    obtain ⟨i,hi⟩ := G.cover x
    exact ⟨_,mem_range_self i,hi⟩
  compact := by
    rintro _ ⟨i,rfl⟩
    rw [G.image]
    exact G.compact i
  injective := by
    rintro _ ⟨i,rfl⟩
    exact G.injective i
  convex := by
    rintro _ ⟨i,rfl⟩
    rw [G.image]
    exact G.convex i
  closed := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [G.intersection]
    exact G.closed i j

theorem adjacent (x y : G.Point) :
    G.sheets.Near x y ↔ ∃ i, x ∈ G.part i ∧ y ∈ G.part i := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hx,hy⟩
    exact ⟨i,hx,hy⟩
  · rintro ⟨i,hx,hy⟩
    exact ⟨_,mem_range_self i,hx,hy⟩

end Identification
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Identification.equal_iff
#print axioms GilbertPollak.Plane.Identification.sheets
#print axioms GilbertPollak.Plane.Identification.adjacent

/-! Numbering the triangles of one cap. The current edge runs from
slot j to slot i. The next triangle removes either i or j from the
remaining interval. Exposed terminal copies have their own slots. -/
namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical

abbrev Face := ℕ × ℕ × ℕ

inductive Ears (p : ℕ → ℂ) : ℕ → ℕ → List Face → Prop
  | triangle (i : ℕ) (turn : 0 < area (p (i+2)) (p i) (p (i+1))) :
      Ears p i (i+2) [(i,i+1,i+2)]
  | low {i j : ℕ} {F : List Face} (turn : 0 < area (p j) (p i) (p (i+1)))
      (rest : Ears p (i+1) j F) : Ears p i j ((i,i+1,j)::F)
  | high {i j : ℕ} {F : List Face} (turn : 0 < area (p (j+1)) (p i) (p j))
      (rest : Ears p i j F) : Ears p i (j+1) ((i,j,j+1)::F)

variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {S : Set ℂ}
  {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

theorem Ears.length (h : Ears p i j F) : i + F.length + 1 = j ∧ i + 2 ≤ j := by
  induction h with
  | triangle => exact ⟨rfl,le_rfl⟩
  | low _ _ ih =>
    rw [List.length_cons]
    omega
  | high _ _ ih =>
    rw [List.length_cons]
    omega

theorem Ears.faces (h : Ears p i j F) :
    ∀ q ∈ F, i ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ j ∧
      0 < area (p q.1) (p q.2.1) (p q.2.2) := by
  induction h with
  | triangle i ht =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [cycle] at ht
    exact ⟨le_rfl,by simp,by simp,le_rfl,ht⟩
  | @low i j F ht rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [cycle] at ht
      have := rest.length.2
      exact ⟨le_rfl,by simp,by dsimp; omega,le_rfl,ht⟩
    exact ⟨(Nat.le_succ i).trans (ih _ hm).1,(ih _ hm).2⟩
  | @high i j F ht rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [cycle] at ht
      have := rest.length.2
      exact ⟨le_rfl,by dsimp; omega,by simp,le_rfl,ht⟩
    obtain ⟨a,b,c,d,e⟩ := ih _ hm
    exact ⟨a,b,c,d.trans (Nat.le_succ _),e⟩

/-- Registration on both sides. The bank goes from the high slot
through the low slot to t. The exterior list runs backwards from the
high slot to t. The two registrations agree at t. -/
def Register (p : ℕ → ℂ) (i j : ℕ) (a b : ℂ) (L K : List ℂ) : Prop :=
  j = i + L.length + K.length ∧
    (∀ n x, (b::L)[n]? = some x → p (i+n) = x) ∧
    (∀ n x, (a::K)[n]? = some x → p (j-n) = x)

theorem Register.first (h : Register p i j a b L K) : p j = a ∧ p i = b :=
  ⟨h.2.2 0 _ rfl,h.2.1 0 _ rfl⟩

def Triangulation.labels {a b t : ℂ} {L K : List ℂ} (T : Triangulation P a b L t K) :
    ℕ → ℕ → List Face :=
  match T with
  | .triangle _ => fun i j => [(i,i+1,j)]
  | .loop _ => fun i j => [(i,i+1,j)]
  | .clip _ rest => fun i j => (i,i+1,j) :: rest.labels (i+1) j
  | .insert _ _ _ rest => fun i j => (i,j-1,j) :: rest.labels i (j-1)

/-- Counting from both ends of the bank avoids any test of equality
between developed positions. -/
theorem Triangulation.indexed (T : Triangulation P a b L t K) (h : Register p i j a b L K) :
    Ears p i j (T.labels i j) := by
  induction T generalizing i j with
  | @triangle a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    subst j
    exact Ears.triangle i (by rw [h.first.1,h.first.2,hc]; exact ht)
  | @loop a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    subst j
    exact Ears.triangle i (by rw [h.first.1,h.first.2,hc]; exact ht)
  | @clip a b c t K L ht _ ih =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have hh : Register p (i+1) j a c L K := by
      refine ⟨?_,?_,h.2.2⟩
      · have := h.1
        rw [List.length_cons] at this
        omega
      intro n x hn
      rw [show i+1+n = i+(n+1) by omega]
      exact h.2.1 (n+1) x (by simpa using hn)
    exact Ears.low (by rw [h.first.1,h.first.2,hc]; exact ht) (ih hh)
  | @insert a b c z t K L _ _ hz _ ih =>
    have len := h.1
    simp only [List.length_cons] at len
    cases j with
    | zero => omega
    | succ j =>
      have he : p j = z := by simpa using (h.2.2 1 z rfl)
      have hh : Register p i j z b (c::L) K := by
        refine ⟨by rw [List.length_cons]; omega,h.2.1,?_⟩
        intro n x hn
        rw [show j-n = j+1-(n+1) by omega]
        exact h.2.2 (n+1) x (by simpa using hn)
      exact Ears.high (by rw [h.first.1,h.first.2,he]; exact hz.1) (ih hh)

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Ears.faces
#print axioms GilbertPollak.Plane.Gap.Triangulation.indexed

namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical
variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {S : Set ℂ}
  {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

private theorem stop_of_trail (h : Trail S P a b L t) : (b::L).getLast? = some t := by
  induction h with
  | last => rfl
  | step _ _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem register_exists (bank : Trail S P a b L t) (outer : (a::K).getLast? = some t) :
    ∃ p, Register p 0 (L.length + K.length) a b L K := by
  let j := L.length + K.length
  let p (i : ℕ) := if i ≤ L.length then ((b::L)[i]?).getD t else ((a::K)[j-i]?).getD t
  refine ⟨p,by simp,?_,?_⟩
  · intro n x hn
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hn
    simp only [List.length_cons] at h
    rw [zero_add]
    unfold p
    rw [ite_eq_left (Nat.le_of_lt_succ h),hn]
    rfl
  · intro n x hn
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hn
    simp only [List.length_cons] at h
    change p (j-n) = x
    unfold p
    have hj : j = L.length + K.length := rfl
    split
    · have h₁ := stop_of_trail bank
      rw [List.getLast?_eq_getElem?,List.length_cons,Nat.add_sub_cancel] at h₁ outer
      rw [show j-n = L.length by omega,h₁]
      rw [show n = K.length by omega,outer] at hn
      exact Option.some.inj hn
    · rw [show j-(j-n) = n by omega,hn]
      rfl

/-- Directed triangle sides. An internal side will occur exactly once
in each direction. The only unpaired sides are on the perimeter. -/
def darts : List Face → List (ℕ × ℕ)
  | [] => []
  | (x,y,z)::F => (x,y)::(y,z)::(z,x)::darts F

def Border (i j x y : ℕ) : Prop :=
  (i ≤ x ∧ y = x+1 ∧ y ≤ j) ∨ (x = j ∧ y = i)

theorem Ears.limits (h : Ears p i j F) :
    ∀ x y, (x,y) ∈ darts F → i ≤ x ∧ x ≤ j ∧ i ≤ y ∧ y ≤ j ∧ x ≠ y := by
  induction h with
  | triangle =>
    intro x y he
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with h|h|h|h
    · omega
    · omega
    · omega
    · cases h
  | low _ rest ih | high _ rest ih =>
    intro x y he
    have := rest.length.2
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with h|h|h|h
    · omega
    · omega
    · omega
    · have := ih x y h
      omega

theorem Ears.no_reverse (h : Ears p i j F) : (i,j) ∉ darts F := by
  induction h with
  | triangle => simp [darts]
  | low _ rest _ | high _ rest _ =>
    have := rest.length.2
    intro he
    simp only [darts,List.mem_cons,Prod.mk.injEq] at he
    rcases he with he|he|he|he
    · omega
    · omega
    · omega
    · have := rest.limits _ _ he
      omega

theorem Ears.unique (h : Ears p i j F) : (darts F).Nodup := by
  induction h with
  | triangle => simp [darts]
  | @low i j F _ rest ih =>
    have hj := rest.length.2
    have h₁ : (i,i+1) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    have h₂ : (j,i) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    simp [darts,h₁,h₂,rest.no_reverse,ih]
    omega
  | @high i j F _ rest ih =>
    have hj := rest.length.2
    have h₁ : (j,j+1) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    have h₂ : (j+1,i) ∉ darts F := fun he => by have := rest.limits _ _ he; omega
    simp [darts,h₁,h₂,rest.no_reverse,ih]
    omega

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.register_exists
#print axioms GilbertPollak.Plane.Gap.Ears.unique

namespace GilbertPollak.Plane.Gap
open scoped Classical
variable {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

set_option maxHeartbeats 1000000 in
theorem Ears.perimeter (h : Ears p i j F) (x y : ℕ) :
    (x,y) ∈ darts F ∧ (y,x) ∉ darts F ↔ Border i j x y := by
  induction h generalizing x y with
  | triangle =>
    simp [darts,Border]
    omega
  | @low i j F _ rest ih | @high i j F _ rest ih =>
    have len := rest.length.2
    have h₁ := rest.limits x y
    have h₂ := rest.limits y x
    have ij := ih x y
    have ji := ih y x
    by_cases hx : (x,y) ∈ darts F <;> by_cases hy : (y,x) ∈ darts F <;>
      simp [darts,hx,hy,Border] at ij ji h₁ h₂ ⊢ <;> omega

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Ears.perimeter

namespace GilbertPollak.Plane.Gap
open scoped Classical
variable {a b t : ℂ} {P : Finset ℂ} {L K : List ℂ} {p : ℕ → ℂ} {i j : ℕ} {F : List Face}

/-- Read off the actual triangles at the given slot, cyclically rotated
so that the slot is the middle vertex. -/
def star (p : ℕ → ℂ) (k : ℕ) : List Face → List (ℂ × ℂ × ℂ)
  | [] => []
  | (x,y,z)::F =>
      if k = x then (p z,p x,p y) :: star p k F
      else if k = y then (p x,p y,p z) :: star p k F
      else if k = z then (p y,p z,p x) :: star p k F
      else star p k F

private theorem before (h : Ears p i j F) {k : ℕ} (hk : k < i) : star p k F = [] := by
  induction h with
  | @triangle i _ =>
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  | @low i j F _ rest ih =>
    have := rest.length.2
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih (by omega)
  | @high i j F _ rest ih =>
    have := rest.length.2
    rw [star,ite_eq_right hk.ne,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ih hk

/-- Connect the algebraic fan certificate to the list of numbered
triangles, including when a repeated exposed mark is present. -/
theorem Triangulation.star_eq (T : Triangulation P a b L t K) (h : Register p i j a b L K)
    (n : ℕ) (hn : n < L.length) :
    star p (i+n) (T.labels i j) = T.incident n := by
  induction T generalizing i j n with
  | @triangle a b c ht =>
    have he : j = i+2 := by simpa [Nat.add_assoc] using h.1
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have en : n = 0 := by simp at hn; omega
    subst n
    simp [labels,incident,star,h.first.1,h.first.2,hc]
  | @loop a b c ht =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    rcases (show n = 0 ∨ n = 1 by simp at hn; omega) with rfl|rfl <;>
      simp [labels,incident,star,h.first.1,h.first.2,hc]
  | @clip a b c t K L ht rest ih =>
    have hc : p (i+1) = c := h.2.1 1 _ rfl
    have len := h.1
    rw [List.length_cons] at hn len
    have hh : Register p (i+1) j a c L K := by
      refine ⟨by omega,?_,h.2.2⟩
      intro m x hm
      rw [show i+1+m = i+(m+1) by omega]
      exact h.2.1 (m+1) x (by simpa using hm)
    match n with
    | 0 =>
      have skip := before (rest.indexed hh) (Nat.lt_succ_self i)
      simp [star,labels,incident,skip,h.first.1,h.first.2,hc]
    | 1 =>
      have hi := ih hh 0 (by omega)
      simp [star,labels,incident,h.first.1,h.first.2,hc] at hi ⊢
      exact hi
    | n+2 =>
      rw [labels,star,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      rw [show i + (n+2) = i+1+(n+1) by omega]
      exact ih hh (n+1) (by omega)
  | @insert a b c z t K L _ _ hz rest ih =>
    have len := h.1
    simp only [List.length_cons] at len hn
    cases j with
    | zero => omega
    | succ j =>
      have he : p j = z := by simpa using (h.2.2 1 z rfl)
      have hh : Register p i j z b (c::L) K := by
        refine ⟨by rw [List.length_cons]; omega,h.2.1,?_⟩
        intro m x hm
        rw [show j-m = j+1-(m+1) by omega]
        exact h.2.2 (m+1) x (by simpa using hm)
      have hi := ih hh n hn
      cases n with
      | zero => simp [labels,incident,star,h.first.1,h.first.2,he] at hi ⊢; exact hi
      | succ n =>
        rw [labels,star,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        exact hi

end GilbertPollak.Plane.Gap
#print axioms GilbertPollak.Plane.Gap.Triangulation.star_eq


/-! It suffices to give the elementary closed pairs of faces. Taking
the equivalence relation generated at each coordinate preserves
closedness, by testing all cuts in the finite set of tile indices. -/
namespace GilbertPollak.Plane
open Set
open scoped Classical

structure Pasting (ι : Type) where
  tile : ι → Set ℂ
  compact : ∀ i, IsCompact (tile i)
  convex : ∀ i, Convex ℝ (tile i)
  pair : ι → ι → Set ℂ
  symm : ∀ i j z, z ∈ pair i j → z ∈ pair j i
  sub : ∀ i j, pair i j ⊆ tile i
  closed : ∀ i j, IsClosed (pair i j)

namespace Pasting
variable {ι : Type} (G : Pasting ι)

def Linked (z : ℂ) (i j : ι) : Prop :=
  ∀ U : Set ι, i ∈ U → j ∉ U → ∃ k ∈ U, ∃ l ∉ U, z ∈ G.pair k l

variable {i j k : ι} {z : ℂ}

theorem linked_symm (h : G.Linked z i j) : G.Linked z j i := by
  intro U hj hi
  obtain ⟨r,hr,s,hs,hp⟩ := h Uᶜ hi (fun hh => hh hj)
  exact ⟨s,not_not.mp hs,r,hr,G.symm _ _ _ hp⟩

theorem linked_trans (h : G.Linked z i j) (g : G.Linked z j k) : G.Linked z i k := by
  intro U hi hk
  by_cases hj : j ∈ U
  · exact g U hj hk
  · exact h U hi hj

theorem linked_iff :
    G.Linked z i j ↔ Relation.ReflTransGen (fun r s => z ∈ G.pair r s) i j := by
  constructor
  · intro h
    let U := {r | Relation.ReflTransGen (fun r s => z ∈ G.pair r s) i r}
    by_contra hn
    obtain ⟨k,hk,l,hl,hp⟩ := h U .refl hn
    exact hl (Relation.ReflTransGen.tail hk hp)
  · intro h
    induction h with
    | refl => exact fun _ hi hn => False.elim (hn hi)
    | tail _ hp ih => exact G.linked_trans ih (fun _ hx hy => ⟨_,hx,_,hy,hp⟩)

variable [Finite ι]

theorem linked_closed (i j : ι) : IsClosed {z | G.Linked z i j} := by
  let C := {U : Set ι // i ∈ U ∧ j ∉ U}
  let A (U : C) := {e : ι × ι // e.1 ∈ U.val ∧ e.2 ∉ U.val}
  have eq : {z | G.Linked z i j} =
      ⋂ U : C, ⋃ e : A U, G.pair e.val.1 e.val.2 := by
    ext z
    constructor
    · intro h
      refine mem_iInter.mpr fun U => ?_
      obtain ⟨r,hr,s,hs,hp⟩ := h U.val U.property.1 U.property.2
      exact mem_iUnion.mpr ⟨⟨(r,s),hr,hs⟩,hp⟩
    · intro h U hi hj
      obtain ⟨e,he⟩ := mem_iUnion.mp (mem_iInter.mp h ⟨U,hi,hj⟩)
      exact ⟨_,e.property.1,_,e.property.2,he⟩
  rw [eq]
  exact isClosed_iInter fun U => isClosed_iUnion_of_finite fun e => G.closed _ _

def glue : Identification ι where
  seam i j := G.tile i ∩ G.tile j ∩ {z | G.Linked z i j}
  symm _ _ _ h := ⟨⟨h.1.2,h.1.1⟩,G.linked_symm h.2⟩
  trans _ _ _ _ h g := ⟨⟨h.1.1,g.1.2⟩,G.linked_trans h.2 g.2⟩
  closed i j := ((G.compact i).isClosed.inter (G.compact j).isClosed).inter (G.linked_closed i j)
  compact i := ((G.compact i).inter_right (G.compact i).isClosed).inter_right (G.linked_closed i i)
  convex i := by
    have e : G.tile i ∩ G.tile i ∩ {z | G.Linked z i i} = G.tile i :=
      Set.ext fun _ => ⟨fun h => h.1.1,fun h => ⟨⟨h,h⟩,fun _ hi hn => False.elim (hn hi)⟩⟩
    rw [e]
    exact G.convex i

theorem glued_pair (h : z ∈ G.pair i j) : z ∈ G.glue.seam i j :=
  ⟨⟨G.sub i j h,G.sub j i (G.symm _ _ _ h)⟩,fun _ hi hj => ⟨i,hi,j,hj,h⟩⟩

theorem glued_tile (i : ι) : G.glue.seam i i = G.tile i :=
  Set.ext fun _ => ⟨fun h => h.1.1,fun h => ⟨⟨h,h⟩,fun _ hi hn => False.elim (hn hi)⟩⟩

end Pasting
end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Pasting.glue
#print axioms GilbertPollak.Plane.Pasting.linked_iff
#print axioms GilbertPollak.Plane.Pasting.glued_pair
