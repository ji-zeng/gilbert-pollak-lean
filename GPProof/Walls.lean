module

public import GPProof.Chords

/-!
# Complementary regions, wall crossings and the lifting argument
-/

@[expose] public section

/-! ## Embedding -/
section
/-!
Straight-line embedding of a minimizing layout. A point on a subtree
can be included in that subtree's network at no extra cost. Re-rooting
at such a point away from the original anchor saves positive length.
This excludes contacts between different children and between a child
and the incoming segment, including contacts in the interiors of edges.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Rows
open scoped Classical
variable {u a b x : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P Q : Finset ℂ} {l r : ℝ} {S U : Set ℂ}

theorem Link.attach (f : Link a (insert x P) l) (g : Link x Q r) :
    Link a (P ∪ Q) (l+r) := by
  obtain ⟨F,j,hl⟩ := f
  obtain ⟨G,k,hr⟩ := g
  refine ⟨F ∪ G, joins_at.mpr ?_, (len_union F G).trans (add_le_add hl hr)⟩
  intro χ hχ y hy
  have H := joins_at.mp j χ (fun e he => hχ e (mem_union_left _ he))
  rcases mem_union.mp hy with hy|hy
  · exact H y (mem_insert_of_mem hy)
  · exact (joins_at.mp k χ (fun e he => hχ e (mem_union_right _ he)) y hy).trans
      (H x (mem_insert_self _ _))

theorem Link.reroot (f : Link a (insert x P) l) : Link x P l := by
  obtain ⟨F,j,hl⟩ := f
  exact ⟨F,fun c h y hy z hz => j c h _ (mem_insert_of_mem hy) _ (mem_insert_of_mem hz),hl⟩

theorem through_point (h : x ∈ segment ℝ a b) : dist a b = dist a x + dist x b := by
  obtain ⟨t,s,ht,hs,eq,rfl⟩ := h
  have e₁ : a - (t • a + s • b) = s • (a - b) := by
    rw [smul_sub,show t • a + s • b = a - s • a + s • b by
      rw [show t = 1 - s by linarith,sub_smul,one_smul]]
    abel
  have e₂ : t • a + s • b - b = t • (a - b) := by
    rw [show s = 1 - t by linarith,sub_smul,one_smul,smul_sub]
    abel
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,e₁,e₂,norm_smul,norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,abs_of_nonneg ht]
  linear_combination -‖a-b‖ * eq

theorem Link.with_point (f : Link b P l) (h : x ∈ segment ℝ a b) :
    Link a (insert x P) (dist a b + l) := by
  have d := through_point h
  have H := (((Link.self x).add (f.extend x)).extend a)
  rw [d,add_assoc]
  simpa only [zero_add,singleton_union] using H

/-- A recursive drawing in which the three pieces at a fork meet only at b. -/
inductive Embedded (u : ℂ) (p : ℕ → ℂ) (X Y : ℕ → ℤ) :
    ℕ → ℕ → Edges → ℂ → ℂ → Finset ℂ → ℝ → Set ℂ → Prop
  | tip {i : ℕ} {a b : ℂ} (h : a ≠ b) (leaf : p (i+1) = b)
      (base : vec u (X i) (Y i) - vec u (X (i+1)) (Y (i+1)) = ray a b) :
      Embedded u p X Y i (i+1) (fun s t => s = i ∧ t = i+1) a b {b}
        (dist a b) (segment ℝ a b)
  | fork {i k j : ℕ} {E F : Edges} {a b c d : ℂ} {P Q : Finset ℂ} {l r : ℝ}
      {S U : Set ℂ} (h : a ≠ b) (base : vec u (X i) (Y i) - vec u (X j) (Y j) = ray a b)
      (left : Embedded u p X Y i k E b c P l S)
      (right : Embedded u p X Y k j F b d Q r U)
      (apart : Disjoint P Q) (balance : ray b a + ray b c + ray b d = 0)
      (positive : det X Y i j < det X Y i k + det X Y k j)
      (siblings : ∀ x ∈ S, x ∈ U → x = b)
      (stem : ∀ x ∈ segment ℝ a b, x ∈ S ∪ U → x = b) :
      Embedded u p X Y i j (fun s t => E s t ∨ F s t ∨ (s = i ∧ t = j))
        a b (P ∪ Q) (dist a b + l + r) (segment ℝ a b ∪ (S ∪ U))

namespace Embedded

theorem layout (T : Embedded u p X Y i j E a b P l S) :
    Layout u p X Y i j E a b P l := by
  induction T with
  | tip h f e => exact .tip h f e
  | fork h b _ _ dis bal pos _ _ ih ir => exact .fork h b ih ir dis bal pos

theorem visit (T : Embedded u p X Y i j E a b P l S) (hx : x ∈ S) :
    Link a (insert x P) l := by
  induction T with
  | @tip i a b h _ _ =>
    simpa using (Link.self b).with_point hx
  | @fork i k j E F a b c d P Q l r S U h he tl tr _ _ _ _ _ ih ir =>
    have L := tl.layout.full.branch.link
    have H := tr.layout.full.branch.link
    rw [add_assoc]
    rcases hx with hx | (hx|hx)
    · exact (L.add H).with_point hx
    · simpa only [insert_union] using ((ih hx).add H).extend a
    · simpa only [union_insert] using (L.add (ir hx)).extend a

theorem save (T : Embedded u p X Y i j E a b P l S) (hx : x ∈ S) (hne : x ≠ a) :
    ∃ k < l, Link x P k := by
  cases T with
  | @tip i a b h _ _ =>
    exact ⟨dist x b,by linarith [through_point hx,dist_pos.mpr hne.symm], (Branch.tip _ _).link⟩
  | @fork i k j E F a b c d P Q l r S U h he tl tr _ _ _ _ _ =>
    have L := tl.layout.full.branch.link
    have H := tr.layout.full.branch.link
    rcases hx with hx | (hx|hx)
    · exact ⟨_, by linarith [through_point hx,dist_pos.mpr hne.symm], (L.add H).extend x⟩
    · have hL : Link b (insert x (P ∪ Q)) (l+r) := by
        simpa only [insert_union] using (tl.visit hx).add H
      exact ⟨_,by linarith [dist_pos.mpr h],hL.reroot⟩
    · have hR : Link b (insert x (P ∪ Q)) (l+r) := by
        simpa only [union_insert] using L.add (tr.visit hx)
      exact ⟨_,by linarith [dist_pos.mpr h],hR.reroot⟩

end Embedded

theorem Layout.embedded (T : Layout u p X Y i j E a b P l)
    (best : l ≤ steiner (insert a P)) : ∃ S, Embedded u p X Y i j E a b P l S := by
  induction T with
  | tip h leaf he => exact ⟨_, .tip h leaf he⟩
  | @fork i k j E F a b c d P Q l r h he tl tr dis bal pos ih ir =>
    have L := tl.full.branch.link
    have H := tr.full.branch.link
    have L' : Link b P (steiner (insert b P)) := (attained_branch _ _ tl.full.branch.nonempty).link
    have H' : Link b Q (steiner (insert b Q)) := (attained_branch _ _ tr.full.branch.nonempty).link
    obtain ⟨S,hS⟩ := ih (by linarith [((L'.add H).extend a).ins])
    obtain ⟨U,hU⟩ := ir (by linarith [((L.add H').extend a).ins])
    refine ⟨_,.fork h he hS hU dis bal pos ?_ ?_⟩
    · intro x hx hy
      by_contra hn
      obtain ⟨t,ht,save⟩ := hU.save hy hn
      have hh := (((hS.visit hx).attach save).extend a).ins
      linarith
    · intro x hx hy
      by_contra hn
      have K : Link b (insert x (P ∪ Q)) (l+r) := by
        rcases hy with hy|hy
        · simpa only [insert_union] using (hS.visit hy).add H
        · simpa only [union_insert] using L.add (hU.visit hy)
      linarith [through_point hx,dist_pos.mpr hn,(K.reroot.extend a).ins]

def Reciprocal.EmbeddedTree (R : Reciprocal a b P l) : Prop :=
  ∃ S, Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S

theorem Reciprocal.embedded_minimum (R : Reciprocal a b P l) (h : l ≤ steiner (insert a P)) :
    R.EmbeddedTree :=
  R.layout.embedded h

end GilbertPollak.Plane
end
end

/-! ## Bridge -/
section
/-!
This reduction uses a topological condition on embedded trees only.
The construction in Inequality.lean supplies it through the implication
from AssemblyLemma. The condition makes no assumption about costs.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- Sufficient construction on embedded full trees. The root is a
distinct terminal. The lower orders do not need this construction. -/
def EmbeddedDiskLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l),
    a ∉ P → 3 < (insert a P).card → R.EmbeddedTree → HasCap R

theorem layouts_of_embedded (build : EmbeddedDiskLemma) : CompleteLayouts := by
  intro T a b _ ha hn R
  apply build a b _ _ R (notMem_erase _ _)
  · rwa [insert_erase ha]
  · exact R.embedded_minimum (by rw [insert_erase ha])

/-- Conditional only on the construction of the physical disk for embedded layouts. -/
theorem gilbert_pollak_of_embedded (build : EmbeddedDiskLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_layouts (layouts_of_embedded build)

/-- The counterexample reduction makes no assumption on physical disks. -/
theorem embedded_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
        R.EmbeddedTree ∧ ¬ HasCap R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,hn⟩ := counterexample_requires_uncappable_layout h
  exact ⟨T,a,b,R,prime,ha,hm,fail,R.embedded_minimum (by rw [insert_erase ha]),hn⟩

end GilbertPollak.Plane
end
end

/-! ## Regions -/
section
/-! A region of an open set in a flat atlas. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- The path and connected components here are intrinsic. -/
def Region (U : Set D) := {S : Set D // ∃ x ∈ U, connectedComponentIn U x = S}

namespace Region
variable {U : Set D}
def pts (C : Region U) : Set D := C.val

def atPoint {x : D} (h : x ∈ U) : Region U := ⟨connectedComponentIn U x, x, h, rfl⟩

theorem mem {x : D} (h : x ∈ U) : x ∈ (atPoint h).pts := mem_connectedComponentIn h

theorem subset (C : Region U) : C.pts ⊆ U := by
  rcases C with ⟨_,x,h,rfl⟩
  exact connectedComponentIn_subset U x

theorem pre (C : Region U) : IsPreconnected C.pts := by
  rcases C with ⟨_,x,h,rfl⟩
  exact isPreconnected_connectedComponentIn

theorem nonempty (C : Region U) : C.pts.Nonempty := by
  rcases C with ⟨_,x,h,rfl⟩
  exact ⟨x,mem_connectedComponentIn h⟩

theorem eq_of_mem {x : D} {C : Region U} (h : x ∈ C.pts) (hx : x ∈ U) :
    atPoint hx = C := by
  rcases C with ⟨_,y,hy,rfl⟩
  exact Subtype.ext (connectedComponentIn_eq h).symm

end Region
end GilbertPollak.Plane.Atlas
end
end

/-! ## Wall -/
section
/-! Local half-disks along a single marked chord. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

def Wall (S : Set D) (p q : D) : Prop :=
  ∃ (x : D) (v : ℂ) (_ : ‖v‖ = 1) (L : A.Line x v),
    L.move L.lo = p ∧ L.move L.hi = q ∧ S = L.move '' Ioo L.lo L.hi

def LeftAt (p q w : D) : Prop := 0 < wedge (A.dev q - A.dev p) (A.dev w - A.dev p)

def NearSide (S : Set D) (p q : D) (V : Set D) : Prop :=
  ∀ z ∈ S, ∃ r > 0, ∀ w ∈ ball z r, A.LeftAt p q w → w ∈ V

/-- U is obtained by removing this chord and finitely many relatively
closed sets disjoint from it. -/
def Around (U S : Set D) : Prop :=
  IsOpen U ∧ U ⊆ {x | A.inside x} ∧ Disjoint U S ∧ S ⊆ interior (U ∪ S)

structure BanksOfWall (U S : Set D) (p q : D) where
  left : Region U
  right : Region U
  lp : p ∈ closure left.pts
  lq : q ∈ closure left.pts
  rp : p ∈ closure right.pts
  rq : q ∈ closure right.pts
  lside : A.NearSide S p q left.pts
  rside : A.NearSide S q p right.pts
  mid : ∃ o ∈ S, ∀ r : ℝ, 0 < r → ∃ w ∈ left.pts, ∃ z ∈ right.pts,
    dist w o < r ∧ dist z o < r ∧ A.dev w + A.dev z = 2 * A.dev o ∧ A.LeftAt p q w
  join : S ⊆ interior (closure left.pts ∪ closure right.pts)
  lc : S ⊆ closure left.pts
  rc : S ⊆ closure right.pts

theorem wall_inside {S : Set D} {p q : D} (h : A.Wall S p q) :
    S ⊆ {x | A.inside x} := by
  obtain ⟨x,v,hv,L,_,_,rfl⟩ := h
  rintro _ ⟨t,ht,rfl⟩
  exact L.interior _ ht.1 ht.2

end GilbertPollak.Plane.Atlas
end
end

/-! ## BoundaryArc -/
section
/-! Side collars in the intrinsic metric. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)

/-- An open boundary interval, directed with the interior on its left.
The endpoints themselves can be reflex marks. -/
structure Arc (p q : D) where
  side : Set D
  connected : IsConnected side
  ends : p ∈ closure side ∧ q ∈ closure side
  disjoint : ∀ z ∈ side, ¬ A.inside z
  collar : ∀ z ∈ side, ∃ r > 0, (∃ C : A.SideChart z, C.r = r) ∧
    ∀ x ∈ ball z r, A.inside x → A.LeftAt p q x

/-- A component adjacent to an open side. -/
structure ArcBank {p q : D} (s : A.Arc p q) (U : Set D) where
  cell : Region U
  src : p ∈ closure cell.pts
  dst : q ∈ closure cell.pts
  collared : ∀ z ∈ s.side, ∃ r > 0, ∀ x ∈ ball z r, A.inside x → x ∈ cell.pts
  approach : ∀ z ∈ s.side, ∀ r > 0, ∃ x ∈ cell.pts, dist x z < r ∧ A.LeftAt p q x

theorem ArcBank.near {p q : D} {s : A.Arc p q} {U : Set D} (B : A.ArcBank s U)
    {z : D} (hz : z ∈ s.side) : z ∈ closure B.cell.pts := by
  refine Metric.mem_closure_iff.mpr ?_
  intro r hr
  obtain ⟨x,hx,hd,_⟩ := B.approach z hz r hr
  exact ⟨x,hx,by rwa [dist_comm]⟩

end GilbertPollak.Plane.Atlas
end
end

/-! ## Outline -/
section
/-!
Geometric input at the boundary, one chord at a time.
An oriented open chord from p to q has a left side and a right side.
On a disk, the left side meets the boundary on the walk from q to p.
The predicate below uses this individual separation property, without a
simultaneous subdivision or a choice of faces.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

inductive Walk {W M : Type*} (start stop : W → M) [DecidableEq W] :
    M → M → Finset W → Prop
  | nil (p) : Walk start stop p p ∅
  | step {p F} (w : W) (rest : Walk start stop (stop w) p F) (fresh : w ∉ F) :
      Walk start stop (start w) p (insert w F)

theorem Walk.sum {W M : Type*} {start stop : W → M} [DecidableEq W] {p q : M} {F : Finset W}
    (h : Walk start stop p q F) (χ : M → ℤ) :
    ∑ w ∈ F, (χ (start w) - χ (stop w)) = χ p - χ q := by
  induction h with
  | nil => simp
  | step w _ fresh ih => rw [sum_insert fresh,ih]; ring

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W : Type} [Fintype W] {M : Finset D} {rim : Rim B M}

/-- The crossing function of a single oriented chord.
The boundary value is taken at an interior point of each open side.
It suffices to have a locally constant integer function with the indicated
values, even without requiring a two-element range elsewhere. -/
structure Separation (A : Atlas D) (S : Set D) (p q : ↥M)
    (start stop : W → ↥M) (mid : W → D) where
  value : D → ℤ
  stable : ∀ x, A.inside x → x ∉ S → ∃ r > 0, ∀ z ∈ Metric.ball x r,
    A.inside z → z ∉ S → value z = value x
  crossing : ∀ o ∈ S, ∃ r > 0, ∀ w z, dist w o < r → dist z o < r →
    A.inside w → A.inside z → A.dev w + A.dev z = 2 * A.dev o → A.LeftAt p q w →
    value w - value z = 1
  trace : W → ℤ
  balance : ∀ χ : ↥M → ℤ, ∑ w, (χ (start w) - χ (stop w)) * trace w = χ q - χ p
  near : ∀ w, ∃ r > 0, ∀ x ∈ Metric.ball (mid w) r, A.inside x →
    value x = trace w

structure Outline (rim : Rim B M) (W : Type) [Fintype W] where
  connected : IsPreconnected {x | A.inside x}
  existsSide : Nonempty W
  start : W → ↥M
  stop : W → ↥M
  side : ∀ w, A.Arc (start w) (stop w)
  mid : W → D
  onSide : ∀ w, mid w ∈ (side w).side
  unmarked : ∀ w z, z ∈ (side w).side → z ∉ M
  label : W → ℕ
  bounded : ∀ w, label w ≤ R.n
  first : ∀ w, B.gap (label w) (start w)
  last : ∀ w, B.gap (label w) (stop w)
  only : ∀ w, ∃ r > 0, ∀ x ∈ Metric.ball (mid w) r, ∀ j, B.gap j x → j = label w
  walk : ∀ i ≤ R.n, Walk start stop (rim.original i) (rim.original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  separate : ∀ S : Set D, ∀ p q : ↥M, A.Wall S p q →
    Nonempty (Separation A S p q start stop mid)

namespace Outline
variable (H : Outline rim W)

theorem side_sum (k : ℕ) (hk : k ≤ R.n) (χ : ↥M → ℤ) :
    ∑ w : W, (χ (H.start w) - χ (H.stop w)) * (if k = H.label w then 1 else 0) =
      χ (rim.original k) - χ (rim.original (Network.nextMark R.n k)) := by
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using (H.walk k hk).sum χ

theorem total (χ : ↥M → ℤ) : ∑ w, (χ (H.start w) - χ (H.stop w)) = 0 := by
  calc
    _ = ∑ w, ∑ k ∈ range (R.n+1),
        (χ (H.start w) - χ (H.stop w)) * (if k = H.label w then 1 else 0) := by
      refine sum_congr rfl ?_
      intro w _
      rw [sum_eq_single_of_mem (H.label w) (mem_range.mpr (Nat.lt_succ_of_le (H.bounded w)))]
      · simp
      · intro k _ hne
        simp [hne]
    _ = ∑ k ∈ range (R.n+1), (χ (rim.original k) -
        χ (rim.original (Network.nextMark R.n k))) := by
      rw [sum_comm]
      exact sum_congr rfl (fun k h => H.side_sum k (Nat.le_of_lt_succ (mem_range.mp h)) χ)
    _ = 0 := by
      rw [sum_range_succ]
      have h : ∑ k ∈ range R.n, (χ (rim.original k) -
          χ (rim.original (Network.nextMark R.n k))) =
          χ (rim.original 0) - χ (rim.original R.n) := by
        rw [← sum_range_sub' (fun k => χ (rim.original k))]
        exact sum_congr rfl fun k hk => by simp [Network.nextMark,mem_range.mp hk]
      rw [h]
      simp [Network.nextMark]

end Outline
end GilbertPollak.Plane
end
end

/-! ## WallFamily -/
section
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
end
end

/-! ## LinkChart -/
section
/-!
The link of a boundary corner is an interval. Parametrize small
circular arcs from the outgoing to the incoming boundary ray. Their
developed images can wind through an angle larger than a full turn.
Only a local orientation condition is used below.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
variable {D : Type} [MetricSpace D] (A : Atlas D)

/-- The radius is measured in the development. The covering condition
only asks for points reachable with that much intrinsic length. -/
structure LinkChart (x : D) (F G : Set D) (R : ℝ) where
  r : ℝ
  pos : 0 < r
  lt : r < R
  f : ℝ → D
  cont : ContinuousOn f (Icc 0 1)
  simple : InjOn f (Ioo 0 1)
  first : f 0 ∈ F
  last : f 1 ∈ G
  inside : ∀ t ∈ Ioo (0 : ℝ) 1, A.inside (f t)
  small : ∀ t ∈ Ioo (0 : ℝ) 1, dist (f t) x ≤ r
  radius : ∀ t ∈ Ioo (0 : ℝ) 1, dist (A.dev (f t)) (A.dev x) = r
  covers : ∀ y, A.inside y → dist y x ≤ r → dist (A.dev y) (A.dev x) = r →
    ∃ t ∈ Ioo (0 : ℝ) 1, f t = y
  orientation : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > 0, ∀ u ∈ Ioo (0 : ℝ) 1, dist u t < d →
    (t < u → A.LeftAt x (f t) (f u)) ∧ (u < t → A.LeftAt (f t) x (f u))

def Corner (x : D) (F G : Set D) : Prop :=
  ∀ R > 0, Nonempty (A.LinkChart x F G R)

variable {A} {S F G : Set D} {p q : D}

theorem left_flip (A : Atlas D) (p q w : D) :
    A.LeftAt q p w ↔ wedge (A.dev q - A.dev p) (A.dev w - A.dev p) < 0 := by
  have he : wedge (A.dev p - A.dev q) (A.dev w - A.dev q) =
      - wedge (A.dev q - A.dev p) (A.dev w - A.dev p) := by
    simp only [wedge,Complex.sub_re,Complex.sub_im]
    ring
  unfold LeftAt
  rw [he,neg_pos]

/-- At one endpoint, the developed radial coordinate on the chord is
strictly increasing, even if other sheets overlap it. -/
theorem ray_wall (wall : A.Wall S p q) :
    ∃ d > 0, ∀ r : ℝ, 0 < r → r < d →
      ∃ y ∈ S, dist y p ≤ r ∧ dist (A.dev y) (A.dev p) = r ∧
        (∀ z ∈ S, dist (A.dev z) (A.dev p) = r → z = y) ∧
        (∀ w, (A.LeftAt p y w → A.LeftAt p q w) ∧ (A.LeftAt y p w → A.LeftAt q p w)) := by
  obtain ⟨x,v,hv,L,rfl,rfl,rfl⟩ := wall
  have h := L.bounds.1.trans L.bounds.2
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl,h.le⟩
  have hu : L.hi ∈ Icc L.lo L.hi := ⟨h.le,le_rfl⟩
  have radial (u : ℝ) (hu : u ∈ Icc L.lo L.hi) :
      dist (A.dev (L.move u)) (A.dev (L.move L.lo)) = u - L.lo := by
    rw [L.straight _ hu,L.straight _ hl,dist_eq_norm,add_sub_add_left_eq_sub,
      ← sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  refine ⟨L.hi - L.lo,sub_pos.mpr h,?_⟩
  intro r hr hr'
  have ht : L.lo + r ∈ Ioo L.lo L.hi := ⟨by linarith, by linarith⟩
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨L.move (L.lo+r), ⟨_,ht,rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [add_sub_cancel_left,abs_of_pos hr] using L.length _ ht' _ hl
  · rw [radial _ ht',add_sub_cancel_left]
  · rintro _ ⟨t,htt,rfl⟩ he
    rw [radial _ (Ioo_subset_Icc_self htt)] at he
    exact congrArg L.move (by linarith)
  · intro w
    rw [A.left_flip (L.move L.lo) (L.move (L.lo+r)),
        A.left_flip (L.move L.lo) (L.move L.hi)]
    unfold LeftAt
    rw [L.straight _ ht',L.straight _ hu,L.straight _ hl,add_sub_add_left_eq_sub,
        add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,add_sub_cancel_left]
    have ew (u : ℝ) (z : ℂ) : wedge (u • v) z = u * wedge v z := by
      simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
    simp only [ew,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left (sub_pos.mpr h),
      imp_self,true_and]
    intro hn
    apply mul_neg_of_pos_of_neg (sub_pos.mpr h)
    exact lt_of_not_ge (fun hw => hn.not_ge (mul_nonneg hr.le hw))

end GilbertPollak.Plane.Atlas
end
end

/-! ## ArcBank -/
section
/-!
Incidence of a face with a boundary arc.

The interior part of a small intrinsic ball centered on a side is a
connected open half-disk. Its component in U is therefore unique.
Overlapping collars propagate that component along the entire arc,
including limit points of the arc in the closure of the component.
-/

set_option autoImplicit false
noncomputable section

namespace GilbertPollak.Plane.Atlas
open Set Metric
variable {D : Type*} [MetricSpace D] {A : Atlas D} {U : Set D} {p q z : D}

/-- The inward part of every sufficiently small ball at a side point
is nonempty and connected. -/
theorem SideChart.connected_half_ball (C : A.SideChart z)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ C.r) :
    IsConnected (ball z r ∩ {w | A.inside w}) := by
  let T := ball (0 : ℂ) r ∩ {w | 0 < C.N w}
  have hc : Convex ℝ T :=
    (convex_ball _ _).inter (convex_halfSpace_gt C.N.toLinearMap.isLinear 0)
  have hn : T.Nonempty := by
    have ho : IsOpen (C.N '' ball (0 : ℂ) r) :=
      C.N.isOpenMap_of_ne_zero C.nonzero _ isOpen_ball
    have hzero : (0 : ℝ) ∈ C.N '' ball (0 : ℂ) r := ⟨0, mem_ball_self hr, map_zero _⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hzero)
    have hmem : δ / 2 ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    obtain ⟨w, hw, he⟩ := hsub hmem
    exact ⟨w, hw, (half_pos hδ).trans_eq he.symm⟩
  have hsub : T ⊆ halfDisk C.N C.r :=
    fun w hw => ⟨ball_subset_ball hle hw.1, (show 0 < C.N w from hw.2).le⟩
  have hdist (w : ℂ) (hw : w ∈ halfDisk C.N C.r) : dist (C.lift w) z = dist w 0 := by
    have h0 : (0 : ℂ) ∈ halfDisk C.N C.r := ⟨mem_ball_self C.pos, (map_zero C.N).ge⟩
    simpa only [C.center] using C.iso _ hw 0 h0
  have himage : C.lift '' T = ball z r ∩ {w | A.inside w} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, (C.inside _ (hsub hw)).mpr hw.2⟩
      rw [mem_ball, hdist _ (hsub hw)]
      exact hw.1
    · rintro ⟨hy, hi⟩
      obtain ⟨hw, he⟩ := C.coordinates (ball_subset_ball hle hy)
      refine ⟨_, ⟨?_, ?_⟩, he⟩
      · rw [mem_ball, ← hdist _ hw, he]
        exact hy
      · apply (C.inside _ hw).mp
        rwa [he]
  rw [← himage]
  exact (hc.isConnected hn).image C.lift (C.continuous.mono hsub)

theorem SideChart.near_inside (C : A.SideChart z) (r : ℝ) (hr : 0 < r) :
    ∃ w ∈ ball z r, A.inside w := by
  obtain ⟨w, hw, hi⟩ :=
    (C.connected_half_ball (lt_min hr C.pos) (min_le_right _ _)).nonempty
  exact ⟨w, ball_subset_ball (min_le_left _ _) hw, hi⟩

private def adjacentAt (A : Atlas D) (z : D) (B : Region U) : Prop :=
  ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ B.pts

private theorem adjacent_exists (C : A.SideChart z)
    (hu : ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    ∃ B : Region U, adjacentAt A z B := by
  obtain ⟨r, hr, h⟩ := hu
  let s := min r C.r
  have hs : 0 < s := lt_min hr C.pos
  have hc := C.connected_half_ball hs (min_le_right _ _)
  have hsub : ball z s ∩ {w | A.inside w} ⊆ U :=
    fun w hw => h w (ball_subset_ball (min_le_left _ _) hw.1) hw.2
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨Region.atPoint (hsub hx), s, hs, ?_⟩
  intro w hw hi
  exact hc.isPreconnected.subset_connectedComponentIn hx hsub ⟨hw, hi⟩

private theorem adjacent_unique (C : A.SideChart z)
    {B E : Region U} (hb : adjacentAt A z B) (he : adjacentAt A z E) : B = E := by
  obtain ⟨b, hb, hB⟩ := hb
  obtain ⟨e, he, hE⟩ := he
  obtain ⟨w, hw, hi⟩ := C.near_inside _ (lt_min hb he)
  have h₁ := hB w (ball_subset_ball (min_le_left _ _) hw) hi
  have h₂ := hE w (ball_subset_ball (min_le_right _ _) hw) hi
  have hu := B.subset h₁
  exact (Region.eq_of_mem h₁ hu).symm.trans (Region.eq_of_mem h₂ hu)

/-- The locally determined component cannot change along a connected
open boundary arc. No openness assumption on U is needed. -/
private theorem arc_component (s : A.Arc p q)
    (around : ∀ z ∈ s.side, ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    ∃ B : Region U, ∀ z ∈ s.side, adjacentAt A z B := by
  have chart (w : D) (hw : w ∈ s.side) : Nonempty (A.SideChart w) := by
    obtain ⟨_, _, ⟨C, _⟩, _⟩ := s.collar w hw
    exact ⟨C⟩
  have local_component (w : D) (hw : w ∈ s.side) : ∃ B : Region U, adjacentAt A w B := by
    obtain ⟨C⟩ := chart w hw
    exact adjacent_exists C (around w hw)
  obtain ⟨x, hx⟩ := s.connected.nonempty
  obtain ⟨B, hB⟩ := local_component x hx
  refine ⟨B, ?_⟩
  intro y hy
  have equiv : adjacentAt A x B ↔ adjacentAt A y B := by
    refine s.connected.isPreconnected.induction₂
      (fun z w => adjacentAt A z B ↔ adjacentAt A w B) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
    intro z hz
    obtain ⟨C⟩ := chart z hz
    obtain ⟨E, hE⟩ := local_component z hz
    obtain ⟨r, hr, hnear⟩ := hE
    have hzE : adjacentAt A z E := ⟨r, hr, hnear⟩
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r / 2, half_pos hr, ?_⟩
    rintro w ⟨hw, hwside⟩
    have hwE : adjacentAt A w E := by
      refine ⟨r / 2, half_pos hr, ?_⟩
      intro v hv hi
      apply hnear v _ hi
      exact (dist_triangle v w z).trans_lt
        (by linarith [mem_ball.mp hv, mem_ball.mp hw])
    constructor
    · intro hzB
      exact (adjacent_unique C hzE hzB) ▸ hwE
    · intro hwB
      obtain ⟨C'⟩ := chart w hwside
      exact (adjacent_unique C' hwE hwB) ▸ hzE
  exact equiv.mp hB

/-- A boundary arc with a free interior collar in U is incident to one
component of U. This component approaches the side from its left,
and its closure contains both endpoint marks. -/
theorem arc_bank (A : Atlas D) {U : Set D} {p q : D} (s : A.Arc p q)
    (around : ∀ z ∈ s.side, ∃ r > 0, ∀ w ∈ ball z r, A.inside w → w ∈ U) :
    Nonempty (A.ArcBank s U) := by
  obtain ⟨B, hB⟩ := arc_component s around
  have approach (z : D) (hz : z ∈ s.side) (r : ℝ) (hr : 0 < r) :
      ∃ x ∈ B.pts, dist x z < r ∧ A.LeftAt p q x := by
    obtain ⟨b, hb, hnear⟩ := hB z hz
    obtain ⟨e, he, ⟨C, _⟩, hleft⟩ := s.collar z hz
    obtain ⟨x, hx, hi⟩ := C.near_inside _ (lt_min hr (lt_min hb he))
    obtain ⟨hr', hbe⟩ := lt_min_iff.mp (mem_ball.mp hx)
    obtain ⟨hb', he'⟩ := lt_min_iff.mp hbe
    exact ⟨x, hnear _ hb' hi, hr', hleft _ he' hi⟩
  have hs : s.side ⊆ closure B.pts := by
    intro z hz
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨x, hx, hd, _⟩ := approach z hz r hr
    exact ⟨x, hx, by rwa [dist_comm]⟩
  have hcl := closure_minimal hs isClosed_closure
  exact ⟨⟨B, hcl s.ends.1, hcl s.ends.2, hB, approach⟩⟩

/-- Two witnesses to side incidence necessarily select the same face. -/
theorem ArcBank.cell_unique {s : A.Arc p q} (B E : A.ArcBank s U) : B.cell = E.cell := by
  obtain ⟨x, hx⟩ := s.connected.nonempty
  obtain ⟨_, _, ⟨C, _⟩, _⟩ := s.collar x hx
  exact adjacent_unique C (B.collared x hx) (E.collared x hx)

end GilbertPollak.Plane.Atlas
end
end

/-! ## RegionPaths -/
section
/-!
Paths in the components of an open subset of the interior of a flat disk.
All path-connected neighborhoods are obtained from interior charts. In
particular, the joining construction across a common wall stays in the
interior and needs no hypotheses about boundary neighborhoods.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

variable {D : Type*} [MetricSpace D] (A : Atlas D) {U : Set D}

/-- Every neighborhood of an interior point contains an open
path-connected neighborhood on one sheet of the development. -/
private theorem chart_neighborhood {x : D} (hx : A.inside x)
    {S : Set D} (ho : IsOpen S) (hs : x ∈ S) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ IsPathConnected V := by
  obtain ⟨C⟩ := A.devChart x hx
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp ho x hs
  let r := min C.r d
  have hr : 0 < r := lt_min C.pos hd
  let B := ball (A.dev x) r
  have hB : B ⊆ ball (A.dev x) C.r := ball_subset_ball (min_le_left _ _)
  have hcenter : A.dev x ∈ B := mem_ball_self hr
  have hpath : IsPathConnected B :=
    (convex_ball _ _).isPathConnected ⟨_, hcenter⟩
  refine ⟨C.lift '' B, C.open_image hB isOpen_ball, ⟨_, hcenter, C.center⟩, ?_,
    hpath.image' (C.continuous.mono hB)⟩
  rintro _ ⟨z, hz, rfl⟩
  apply hsub
  rw [mem_ball, ← C.iso _ (C.lift_mem z (hB hz)) _ (mem_ball_self C.pos),
    C.dev_lift _ (hB hz)]
  exact (mem_ball.mp hz).trans_le (min_le_right _ _)

/-- The connected components of an open set contained in the interior
are themselves open in the intrinsic metric. -/
theorem region_open (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) : IsOpen C.pts := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hu := C.subset hx
  obtain ⟨V, hv, hxv, hsub, hp⟩ := A.chart_neighborhood (hi hu) ho hu
  refine Filter.mem_of_superset (hv.mem_nhds hxv) ?_
  rw [← Region.eq_of_mem hx hu]
  exact hp.isConnected.isPreconnected.subset_connectedComponentIn hxv hsub

/-- Path connectivity is a local equivalence relation here. Propagate
it on the preconnected region using open neighborhoods inside it. -/
private theorem region_joined (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) {x y : D} (hx : x ∈ C.pts) (hy : y ∈ C.pts) :
    JoinedIn C.pts x y := by
  refine C.pre.induction₂ (JoinedIn C.pts) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨V, hv, hzv, hsub, hp⟩ :=
    A.chart_neighborhood (hi (C.subset hz)) (A.region_open ho hi C) hz
  refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hzv)) ?_
  intro w hw
  exact (hp.joinedIn z hzv w hw).mono hsub

private theorem real_path {S : Set D} {x y : D} (h : JoinedIn S x y) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t, c t ∈ S := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one, ?_⟩
  rw [← range_subset_iff, p.extend_range]
  exact range_subset_iff.mpr hp

/-- A path in a single region, extended constantly outside the unit interval. -/
theorem region_path (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C : Region U) {x y : D} (hx : x ∈ C.pts) (hy : y ∈ C.pts) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t, c t ∈ C.pts :=
  real_path (A.region_joined ho hi C hx hy)

/-- A small neighborhood around the common point meets both regions.
Join the two chosen points there and concatenate with paths in the regions. -/
theorem region_bridge (ho : IsOpen U) (hi : U ⊆ {x | A.inside x})
    (C K : Region U) {o : D} (hc : o ∈ closure C.pts) (hk : o ∈ closure K.pts)
    (hoi : A.inside o) (hb : o ∈ interior (closure C.pts ∪ closure K.pts))
    {x y : D} (hx : x ∈ C.pts) (hy : y ∈ K.pts) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ t, A.inside (c t) ∧ c t ∈ interior (closure C.pts ∪ closure K.pts) := by
  let S := {z | A.inside z} ∩ interior (closure C.pts ∪ closure K.pts)
  have hS : IsOpen S := A.interior_open.inter isOpen_interior
  have hC : C.pts ⊆ S := subset_inter (C.subset.trans hi)
    (interior_maximal (subset_closure.trans subset_union_left) (A.region_open ho hi C))
  have hK : K.pts ⊆ S := subset_inter (K.subset.trans hi)
    (interior_maximal (subset_closure.trans subset_union_right) (A.region_open ho hi K))
  obtain ⟨V, hv, hov, hsub, hp⟩ := A.chart_neighborhood hoi hS ⟨hoi, hb⟩
  obtain ⟨a, hav, hac⟩ := mem_closure_iff.mp hc V hv hov
  obtain ⟨b, hbv, hbk⟩ := mem_closure_iff.mp hk V hv hov
  have hxa := (A.region_joined ho hi C hx hac).mono hC
  have hab := (hp.joinedIn a hav b hbv).mono hsub
  have hby := (A.region_joined ho hi K hbk hy).mono hK
  exact real_path ((hxa.trans hab).trans hby)

end GilbertPollak.Plane.Atlas
end
end

/-! ## RegionChain -/
section
/-!
Connectedness of the adjacency graph of the regions. A label that agrees
across every wall extends to a locally constant label on the interior.
The argument uses only neighborhoods where the closures of two regions
cover the neighborhood, without any condition on the boundary of the disk.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

/-- Local equality of integer labels on a preconnected metric subspace
implies equality at any two of its points. -/
theorem eq_on_preconnected {D : Type*} [MetricSpace D] {S : Set D}
    (hs : IsPreconnected S) (f : D → ℤ)
    (hf : ∀ x ∈ S, ∃ r > 0, ∀ z ∈ ball x r, z ∈ S → f z = f x)
    {x y : D} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  refine hs.induction₂ (fun z w => f z = f w) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨r, hr, he⟩ := hf z hz
  exact Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, fun w hw => (he w hw.1 hw.2).symm⟩

/-- All region labels coincide if labels agree across each specified
pair and those pairs cover the interior outside the open regions. -/
theorem region_chain {D E : Type*} [MetricSpace D] (A : Atlas D) {U : Set D}
    (ho : IsOpen U) (hi : U ⊆ {x | A.inside x}) (hc : IsPreconnected {x | A.inside x})
    (left right : E → Region U)
    (cover : ∀ x, A.inside x → x ∉ U → ∃ e, x ∈ closure (left e).pts ∧
      x ∈ closure (right e).pts ∧ x ∈ interior (closure (left e).pts ∪ closure (right e).pts))
    (f : Region U → ℤ) (hf : ∀ e, f (left e) = f (right e)) (v w : Region U) :
    f v = f w := by
  -- An open region meeting the closure of another region equals it.
  have same (C K : Region U) {z : D} (hz : z ∈ C.pts) (hk : z ∈ closure K.pts) :
      C = K := by
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp hk C.pts (A.region_open ho hi C) hz
    have hu := C.subset ha
    exact (Region.eq_of_mem ha hu).symm.trans (Region.eq_of_mem ha' hu)
  -- In a region itself use that region on both sides. Outside the
  -- interior the choice has no mathematical role.
  have neighbors (x : D) : ∃ C K : Region U, A.inside x →
      x ∈ closure C.pts ∧ f C = f K ∧ x ∈ interior (closure C.pts ∪ closure K.pts) := by
    by_cases h : A.inside x
    · by_cases hu : x ∈ U
      · let C := Region.atPoint hu
        have hx : x ∈ C.pts := Region.mem hu
        refine ⟨C, C, fun _ => ⟨subset_closure hx, rfl, ?_⟩⟩
        exact interior_maximal (subset_closure.trans subset_union_left)
          (A.region_open ho hi C) hx
      · obtain ⟨e, he, _, hnb⟩ := cover x h hu
        exact ⟨left e, right e, fun _ => ⟨he, hf e, hnb⟩⟩
    · exact ⟨v, v, fun hx => (h hx).elim⟩
  choose L R hLR using neighbors
  -- At a nearby point z the chosen region L z accumulates at z.
  -- A point of that region in the covering neighborhood identifies it
  -- with one of the two regions supplying the common label at x.
  have loc (x : D) (hx : x ∈ {x | A.inside x}) :
      ∃ r > 0, ∀ z ∈ ball x r, z ∈ {x | A.inside x} → f (L z) = f (L x) := by
    obtain ⟨_, he, hnb⟩ := hLR x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hnb
    refine ⟨r, hr, ?_⟩
    intro z hz hz'
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp (hLR z hz').1 (ball x r) isOpen_ball hz
    rcases interior_subset (hsub ha) with hL | hR
    · exact congrArg f (same (L z) (L x) ha' hL)
    · exact (congrArg f (same (L z) (R x) ha' hR)).trans he.symm
  obtain ⟨x, hx⟩ := v.nonempty
  obtain ⟨y, hy⟩ := w.nonempty
  have hx' := hi (v.subset hx)
  have hy' := hi (w.subset hy)
  rw [same v (L x) hx (hLR x hx').1, same w (L y) hy (hLR y hy').1]
  exact eq_on_preconnected hc (fun z => f (L z)) loc hx' hy'

end GilbertPollak.Plane.Atlas
end
end

/-! ## Jump -/
section
/-! Local data of a crossing number on the complement of an open chord. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set
variable {D : Type} [MetricSpace D] (A : Atlas D)

structure Jump (S : Set D) (p q : D) where
  value : D → ℤ
  stable : ∀ x, A.inside x → x ∉ S → ∃ r > 0, ∀ z ∈ ball x r,
    A.inside z → z ∉ S → value z = value x
  left : A.NearSide S p q {z | A.inside z → value z = 1}
  right : A.NearSide S q p {z | A.inside z → value z = 0}

namespace Jump
variable {A} {S : Set D} {p q : D} (J : A.Jump S p q)

def Trace (F : Set D) (k : ℤ) : Prop :=
  ∀ z ∈ F, ∃ r > 0, ∀ x ∈ ball z r, A.inside x → J.value x = k

theorem same {T : Set D} (hc : IsPreconnected T)
    (hi : ∀ x ∈ T, A.inside x ∧ x ∉ S) {x y : D} (hx : x ∈ T) (hy : y ∈ T) :
    J.value x = J.value y := by
  apply eq_on_preconnected hc J.value _ hx hy
  intro z hz
  obtain ⟨r, hr, h⟩ := J.stable z (hi z hz).1 (hi z hz).2
  exact ⟨r, hr, fun w hw hw' => h w hw (hi w hw').1 (hi w hw').2⟩

theorem trace {a b : D} (wall : A.Wall S p q) (L : A.Arc a b)
    (hp : ∀ z ∈ L.side, z ≠ p) (hq : ∀ z ∈ L.side, z ≠ q) :
    ∃ k, J.Trace L.side k := by
  let T := fun _ : Unit => S
  have walls : ∀ i, A.Wall (T i) p q := fun _ => wall
  obtain ⟨B⟩ := A.arc_bank L (U := A.remainder T)
    (fun z hz => remainder_side (p := fun _ => p) (q := fun _ => q)
      walls (L.disjoint z hz) (fun _ => hp z hz) (fun _ => hq z hz))
  obtain ⟨x,hx⟩ := B.cell.nonempty
  have hi (y : D) (hy : y ∈ B.cell.pts) : A.inside y ∧ y ∉ S :=
    ⟨(B.cell.subset hy).1,fun h => (B.cell.subset hy).2 (mem_iUnion.mpr ⟨(),h⟩)⟩
  refine ⟨J.value x,?_⟩
  intro z hz
  obtain ⟨r,hr,h⟩ := B.collared z hz
  exact ⟨r,hr,fun w hw hiw => J.same B.cell.pre hi (h w hw hiw) hx⟩

end Jump
end GilbertPollak.Plane.Atlas
end
end

/-! ## LinkStep -/
section
/-! Transport of the two constant labels along an oriented link.
Only the initial mark of an oriented chord needs a signed analysis. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas.Jump
open Set Metric
variable {D : Type} [MetricSpace D] {A : Atlas D}
  {p q x : D} {F G S : Set D} (J : A.Jump S p q)
  {i j : ℤ}

private theorem bridge {f : ℝ → D} (hf : ContinuousOn f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hi : ∀ t ∈ Ioo a b, A.inside (f t) ∧ f t ∉ S)
    (h₁ : ∃ r > 0, ∀ t ∈ Ioo a b, dist t a < r → J.value (f t) = i)
    (h₂ : ∃ r > 0, ∀ t ∈ Ioo a b, dist t b < r → J.value (f t) = j) :
    i = j := by
  obtain ⟨r, hr, h⟩ := h₁
  obtain ⟨s, hs, k⟩ := h₂
  have hc : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.mp
    (show a ∈ closure (Ioo a b) by rw [hc]; exact ⟨le_rfl,hab.le⟩) r hr
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp
    (show b ∈ closure (Ioo a b) by rw [hc]; exact ⟨hab.le,le_rfl⟩) s hs
  rw [← h u hu (by rwa [dist_comm]),← k v hv (by rwa [dist_comm])]
  have sub : Ioo a b ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
  apply J.same (isPreconnected_Ioo.image f (hf.mono sub)) _ (mem_image_of_mem f hu)
    (mem_image_of_mem f hv)
  rintro _ ⟨t,ht,rfl⟩
  exact hi t ht

private theorem at_end {f : ℝ → D} (hf : ContinuousOn f (Icc 0 1))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hi : ∀ t ∈ Ioo (0 : ℝ) 1, A.inside (f t))
    (h : J.Trace F i) (hx : f a ∈ F) {U : Set ℝ} (hu : U ⊆ Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ t ∈ U, dist t a < r → J.value (f t) = i := by
  obtain ⟨r, hr, hh⟩ := h _ hx
  obtain ⟨s, hs, he⟩ := Metric.continuousOn_iff.mp hf a ha r hr
  exact ⟨s,hs,fun t ht ht' => hh _ (he t (Ioo_subset_Icc_self (hu ht)) ht') (hi t (hu ht))⟩

theorem corner_away (wall : A.Wall S p q) (cx : A.Corner x F G)
    (hx : ¬ A.inside x) (hp : x ≠ p) (hq : x ≠ q)
    (hF : J.Trace F i) (hG : J.Trace G j) : i = j := by
  have out : x ∈ (insert p (insert q S))ᶜ := by
    simp [hp,hq,show x ∉ S from fun h => hx (A.wall_inside wall h)]
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (wall_compact wall).isClosed.isOpen_compl x out
  obtain ⟨C⟩ := cx r hr
  apply J.bridge C.cont le_rfl le_rfl zero_lt_one _
    (J.at_end C.cont ⟨le_rfl,zero_le_one⟩ C.inside hF C.first Subset.rfl)
    (J.at_end C.cont ⟨zero_le_one,le_rfl⟩ C.inside hG C.last Subset.rfl)
  intro t ht
  exact ⟨C.inside t ht,fun hz => h (mem_ball.mpr ((C.small t ht).trans_lt C.lt))
    (Or.inr (Or.inr hz))⟩

theorem corner_start (wall : A.Wall S p q) (cp : A.Corner p F G)
    (hF : J.Trace F i) (hG : J.Trace G j) : i = 0 ∧ j = 1 := by
  obtain ⟨d,hd,hd'⟩ := ray_wall wall
  obtain ⟨C⟩ := cp d hd
  obtain ⟨y,hy,h₁,h₂,unique,side⟩ := hd' C.r C.pos C.lt
  obtain ⟨u,hu,he⟩ := C.covers y (A.wall_inside wall hy) h₁ h₂
  subst y
  have outside (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hne : t ≠ u) :
      A.inside (C.f t) ∧ C.f t ∉ S :=
    ⟨C.inside t ht,fun h => hne (C.simple ht hu (unique _ h (C.radius t ht)))⟩
  obtain ⟨δ,hδ,orient⟩ := C.orientation u hu
  have bef : Ioo 0 u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2.le
  have aft : Ioo u 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1.le
  constructor
  · apply J.bridge C.cont le_rfl hu.2.le hu.1
      (fun t ht => outside _ (bef ht) ht.2.ne)
      (J.at_end C.cont ⟨le_rfl,zero_le_one⟩ C.inside hF C.first bef)
    obtain ⟨r,hr,h⟩ := J.right _ hy
    obtain ⟨s,hs,hh⟩ := Metric.continuousOn_iff.mp C.cont u (Ioo_subset_Icc_self hu) r hr
    refine ⟨min s δ,lt_min hs hδ,?_⟩
    intro t ht ht'
    exact h _ (hh t (Ioo_subset_Icc_self (bef ht)) (lt_min_iff.mp ht').1)
      ((side _).2 ((orient t (bef ht) (lt_min_iff.mp ht').2).2 ht.2)) (C.inside _ (bef ht))
  · symm
    apply J.bridge C.cont hu.1.le le_rfl hu.2
      (fun t ht => outside _ (aft ht) ht.1.ne') _
      (J.at_end C.cont ⟨zero_le_one,le_rfl⟩ C.inside hG C.last aft)
    obtain ⟨r,hr,h⟩ := J.left _ hy
    obtain ⟨s,hs,hh⟩ := Metric.continuousOn_iff.mp C.cont u (Ioo_subset_Icc_self hu) r hr
    refine ⟨min s δ,lt_min hs hδ,?_⟩
    intro t ht ht'
    exact h _ (hh t (Ioo_subset_Icc_self (aft ht)) (lt_min_iff.mp ht').1)
      ((side _).1 ((orient t (aft ht) (lt_min_iff.mp ht').2).1 ht.1)) (C.inside _ (aft ht))

end GilbertPollak.Plane.Atlas.Jump
end
end

/-! ## WallBanks -/
section
/-!
The two local sides of a lifted straight chord. All neighborhoods,
components and closures are intrinsic to the disk. Overlapping developed
images have no effect on the selection of a component along each bank.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas

open Set Metric
variable {D : Type*} [MetricSpace D] (A : Atlas D)
    {U S : Set D} {p q x : D}

private def sideValue (a b w : ℂ) : ℝ := wedge (b-a) (w-a)

private theorem side_reverse (a b w : ℂ) : sideValue b a w = -sideValue a b w := by
  simp only [sideValue, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem side_normal (a b w : ℂ) (t : ℝ) :
    sideValue a b (w + t • (Complex.I * (b-a))) = sideValue a b w + t * ‖b-a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sideValue, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem side_convex (a b : ℂ) : Convex ℝ {w | 0 < sideValue a b w} := by
  intro u hu v hv s t hs ht hst
  change 0 < sideValue a b u at hu
  change 0 < sideValue a b v at hv
  change 0 < sideValue a b (s • u + t • v)
  have he : sideValue a b (s • u + t • v) = s * sideValue a b u + t * sideValue a b v := by
    simp only [sideValue, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination ((b.re-a.re)*a.im - (b.im-a.im)*a.re) * hst
  rw [he]
  rcases hs.eq_or_lt with h | h
  · have ht' : 0 < t := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs hu.le) (mul_pos ht' hv)
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg ht hv.le)

/-- Connectedness and incidence of the open chord, independently of
the number of times the whole disk covers a point of the plane. -/
private theorem wall_data (h : A.Wall S p q) :
    IsPreconnected S ∧ S.Nonempty ∧ p ∈ closure S ∧ q ∈ closure S ∧ A.dev p ≠ A.dev q ∧
    ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0 := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  have hlt : L.lo < L.hi := L.bounds.1.trans L.bounds.2
  have hc : ContinuousOn L.move (Icc L.lo L.hi) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht r hr
    refine ⟨r, hr, ?_⟩
    intro s hs hst
    rw [Real.dist_eq] at hst
    exact (L.length s hs t ht).trans_lt hst
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl, hlt.le⟩
  have hr : L.hi ∈ Icc L.lo L.hi := ⟨hlt.le, le_rfl⟩
  have hend (t : ℝ) (ht : t ∈ Icc L.lo L.hi) :
      L.move t ∈ closure (L.move '' Ioo L.lo L.hi) := by
    apply ((hc t ht).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo hlt.ne]
  refine ⟨isPreconnected_Ioo.image _ (hc.mono Ioo_subset_Icc_self),
    ⟨L.move 0, 0, L.bounds, rfl⟩, hend _ hl, hend _ hr, ?_, ?_⟩
  · apply dist_pos.mp
    rw [L.straight _ hl, L.straight _ hr, dist_eq_norm, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  · rintro _ ⟨t, ht, rfl⟩
    rw [L.straight _ hl, L.straight _ hr, L.straight _ (Ioo_subset_Icc_self ht)]
    simp only [sideValue, wedge, add_sub_add_left_eq_sub, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- At every interior point on the developed line, arbitrarily close
opposite points exist in the same chart. Their midpoint is exact. -/
private theorem opposite (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0) (r : ℝ) (hr : 0 < r) :
    ∃ w z, dist w x < r ∧ dist z x < r ∧ A.dev w + A.dev z = 2 * A.dev x ∧
      A.LeftAt p q w ∧ A.LeftAt q p z := by
  obtain ⟨R, hR, _, hchart, hsurj⟩ := A.chart x hx
  let n := Complex.I * (A.dev q - A.dev p)
  have hnorm : 0 < ‖A.dev q - A.dev p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hn : 0 < ‖n‖ := by simpa [n] using hnorm
  let d := min r R / 2
  have hd : 0 < d := half_pos (lt_min hr hR)
  have hdr : d < r := (half_lt_self (lt_min hr hR)).trans_le (min_le_left _ _)
  have hdR : d < R := (half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _)
  let t := d / ‖n‖
  have ht : 0 < t := div_pos hd hn
  have he (s : ℝ) (hs : |s| = t) : dist (A.dev x + s • n) (A.dev x) = d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    exact div_mul_cancel₀ _ hn.ne'
  have lift (s : ℝ) (hs : |s| = t) :
      ∃ y, dist y x < r ∧ A.dev y = A.dev x + s • n := by
    obtain ⟨y, hy, hy'⟩ := hsurj _ ((he s hs).trans_lt hdR)
    refine ⟨y, ?_, hy'⟩
    rwa [← hchart _ hy _ (mem_ball_self hR), hy', he s hs]
  obtain ⟨w, hw, hw'⟩ := lift t (abs_of_pos ht)
  obtain ⟨z, hz', hz''⟩ := lift (-t) (by rw [abs_neg, abs_of_pos ht])
  refine ⟨w, z, hw, hz', ?_, ?_, ?_⟩
  · rw [hw', hz'', neg_smul, two_mul]
    abel
  · change 0 < sideValue (A.dev p) (A.dev q) (A.dev w)
    rw [hw', side_normal, hz, zero_add]
    exact mul_pos ht (sq_pos_of_pos hnorm)
  · change 0 < sideValue (A.dev q) (A.dev p) (A.dev z)
    rw [side_reverse, hz'', side_normal, hz, zero_add, neg_mul, neg_neg]
    exact mul_pos ht (sq_pos_of_pos hnorm)

private def halfBall (p q x : D) (r : ℝ) : Set D :=
  {y | dist y x < r ∧ A.LeftAt p q y}

/-- Lift the convex open half-ball using a single inverse branch. -/
private theorem half_connected (C : A.DevChart x) (p q : D) {r : ℝ} (hr : r ≤ C.r) :
    IsPreconnected (A.halfBall p q x r) := by
  let T := ball (A.dev x) r ∩ {w | 0 < sideValue (A.dev p) (A.dev q) w}
  have hcv : Convex ℝ T := (convex_ball _ _).inter (side_convex _ _)
  have hsub : T ⊆ ball (A.dev x) C.r := fun _ h => ball_subset_ball hr h.1
  have he : A.halfBall p q x r = C.lift '' T := by
    ext y
    constructor
    · rintro ⟨hy, h⟩
      have hy' : y ∈ ball x C.r := hy.trans_le hr
      have hd : A.dev y ∈ ball (A.dev x) r := by
        rwa [mem_ball, C.iso _ hy' _ (mem_ball_self C.pos)]
      exact ⟨A.dev y, ⟨hd, h⟩, C.lift_dev hy'⟩
    · rintro ⟨w, hw, rfl⟩
      have h := hsub hw
      constructor
      · rw [← C.iso _ (C.lift_mem _ h) _ (mem_ball_self C.pos), C.dev_lift _ h]
        exact hw.1
      · change 0 < sideValue (A.dev p) (A.dev q) (A.dev (C.lift w))
        rw [C.dev_lift _ h]
        exact hw.2
  rw [he]
  exact hcv.isPreconnected.image C.lift (C.continuous.mono hsub)

/-- The indicated region occupies this side of a neighborhood of x. -/
private def occupies (p q : D) (B : Region U) (x : D) : Prop :=
  ∃ r > 0, A.halfBall p q x r ⊆ B.pts

private theorem local_bank (hx : A.inside x) (hxS : x ∈ S) (hne : A.dev p ≠ A.dev q)
    (hz : ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0)
    (ha : A.Around U S) : ∃ B : Region U, A.occupies p q B x := by
  obtain ⟨C⟩ := A.devChart x hx
  obtain ⟨d, hd, hnear⟩ := Metric.isOpen_iff.mp isOpen_interior x (ha.2.2.2 hxS)
  let r := min d C.r
  have hr : 0 < r := lt_min hd C.pos
  have hsub : A.halfBall p q x r ⊆ U := by
    rintro y ⟨hy, h⟩
    have hu : y ∈ U ∪ S := interior_subset (hnear (hy.trans_le (min_le_left _ _)))
    apply hu.resolve_right
    intro hyS
    exact h.ne (hz y hyS).symm
  obtain ⟨w, _, hw, _, _, hL, _⟩ := A.opposite hx hne (hz _ hxS) r hr
  have hw' : w ∈ A.halfBall p q x r := ⟨hw, hL⟩
  have hc := A.half_connected C p q (show r ≤ C.r from min_le_right _ _)
  exact ⟨Region.atPoint (hsub hw'), r, hr, hc.subset_connectedComponentIn hw' hsub⟩

private theorem unique_bank {B F : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0)
    (hB : A.occupies p q B x) (hF : A.occupies p q F x) : B = F := by
  obtain ⟨a, ha, h₁⟩ := hB
  obtain ⟨b, hb, h₂⟩ := hF
  obtain ⟨w, _, hw, _, _, hw', _⟩ := A.opposite hx hne hz (min a b) (lt_min ha hb)
  obtain ⟨hwa, hwb⟩ := lt_min_iff.mp hw
  have h₃ : w ∈ B.pts := h₁ ⟨hwa, hw'⟩
  have h₄ : w ∈ F.pts := h₂ ⟨hwb, hw'⟩
  have hu := B.subset h₃
  exact (Region.eq_of_mem h₃ hu).symm.trans (Region.eq_of_mem h₄ hu)

private theorem shrink {B : Region U} {r : ℝ}
    (h : A.halfBall p q x r ⊆ B.pts) {y : D} (hy : dist y x < r) :
    A.occupies p q B y := by
  refine ⟨r - dist y x, sub_pos.mpr hy, ?_⟩
  rintro z ⟨hz, hL⟩
  exact h ⟨by linarith [dist_triangle z y x], hL⟩

/-- A fixed side selects the same connected component all along the
wall. Nearby centers inherit a smaller half-ball in the same component. -/
private theorem along_wall (hc : IsPreconnected S) (hneS : S.Nonempty)
    (hi : S ⊆ {x | A.inside x}) (hne : A.dev p ≠ A.dev q)
    (hz : ∀ z ∈ S, sideValue (A.dev p) (A.dev q) (A.dev z) = 0)
    (ha : A.Around U S) : ∃ B : Region U, A.NearSide S p q B.pts := by
  obtain ⟨o, ho⟩ := hneS
  obtain ⟨B, hB⟩ := A.local_bank (hi ho) ho hne hz ha
  refine ⟨B, ?_⟩
  intro y hy
  have h : A.occupies p q B o ↔ A.occupies p q B y := by
    refine hc.induction₂ (fun a b => A.occupies p q B a ↔ A.occupies p q B b) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ho hy
    intro z hzs
    obtain ⟨F, hF⟩ := A.local_bank (hi hzs) hzs hne hz ha
    obtain ⟨r, hr, hnear⟩ := hF
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r, hr, ?_⟩
    intro w hw
    have h₁ : A.occupies p q F z := ⟨r, hr, hnear⟩
    have h₂ : A.occupies p q F w := A.shrink hnear hw.1
    constructor
    · intro h'
      have he := A.unique_bank (hi hzs) hne (hz _ hzs) h' h₁
      rwa [he]
    · intro h'
      have he := A.unique_bank (hi hw.2) hne (hz _ hw.2) h' h₂
      rwa [he]
  obtain ⟨r, hr, hsub⟩ := h.mp hB
  exact ⟨r, hr, fun _ hw hL => hsub ⟨hw, hL⟩⟩

private theorem attends {B : Region U} (h : A.NearSide S p q B.pts)
    (hx : x ∈ S) : A.occupies p q B x := by
  obtain ⟨r, hr, hside⟩ := h x hx
  exact ⟨r, hr, fun _ hw => hside _ hw.1 hw.2⟩

private theorem bank_closure {B : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hz : sideValue (A.dev p) (A.dev q) (A.dev x) = 0)
    (h : A.occupies p q B x) : x ∈ closure B.pts := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hsub⟩ := h
  obtain ⟨w, _, hw, _, _, hL, _⟩ := A.opposite hx hne hz (min ε r) (lt_min hε hr)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hw
  exact ⟨w, hsub ⟨h₂, hL⟩, by rwa [dist_comm]⟩

/-- The two closures fill a neighborhood of each wall point. Points
on the supporting line can be approached normally inside the chart,
without identifying the supporting line with its projection. -/
private theorem together {B F : Region U} (hx : A.inside x) (hne : A.dev p ≠ A.dev q)
    (hB : A.occupies p q B x) (hF : A.occupies q p F x) :
    x ∈ interior (closure B.pts ∪ closure F.pts) := by
  obtain ⟨r, hr, hin, _, _⟩ := A.chart x hx
  obtain ⟨a, ha, h₁⟩ := hB
  obtain ⟨b, hb, h₂⟩ := hF
  let d := min r (min a b)
  have hd : 0 < d := lt_min hr (lt_min ha hb)
  have hsub : ball x d ⊆ closure B.pts ∪ closure F.pts := by
    intro w hw
    obtain ⟨hwr, h'⟩ := lt_min_iff.mp (show dist w x < d from hw)
    obtain ⟨hwa, hwb⟩ := lt_min_iff.mp h'
    rcases lt_trichotomy 0 (sideValue (A.dev p) (A.dev q) (A.dev w)) with h | h | h
    · exact Or.inl (subset_closure (h₁ ⟨hwa, h⟩))
    · exact Or.inl (A.bank_closure (hin _ hwr) hne h.symm (A.shrink h₁ hwa))
    · have hL : A.LeftAt q p w := by
        change 0 < sideValue (A.dev q) (A.dev p) (A.dev w)
        rw [side_reverse]
        exact neg_pos.mpr h
      exact Or.inr (subset_closure (h₂ ⟨hwb, hL⟩))
  exact interior_maximal hsub isOpen_ball (mem_ball_self hd)

/-- A straight wall with a free neighborhood has a well-defined
region on each side. Both closures reach both endpoints. -/
theorem wall_banks (A : Atlas D) {U S : Set D} {p q : D}
    (h : A.Wall S p q) (around : A.Around U S) : Nonempty (A.BanksOfWall U S p q) := by
  obtain ⟨hc, hn, hp, hq, hne, hz⟩ := A.wall_data h
  have hi := A.wall_inside h
  have hz' (x : D) (hx : x ∈ S) : sideValue (A.dev q) (A.dev p) (A.dev x) = 0 := by
    rw [side_reverse, hz _ hx, neg_zero]
  obtain ⟨B, hB⟩ := A.along_wall hc hn hi hne hz around
  obtain ⟨F, hF⟩ := A.along_wall hc hn hi hne.symm hz' around
  have h₁ : S ⊆ closure B.pts :=
    fun z hs => A.bank_closure (hi hs) hne (hz _ hs) (A.attends hB hs)
  have h₂ : S ⊆ closure F.pts :=
    fun z hs => A.bank_closure (hi hs) hne.symm (hz' _ hs) (A.attends hF hs)
  have h₃ := closure_minimal h₁ isClosed_closure
  have h₄ := closure_minimal h₂ isClosed_closure
  refine ⟨B, F, h₃ hp, h₃ hq, h₄ hp, h₄ hq, hB, hF, ?_, ?_, h₁, h₂⟩
  · obtain ⟨o, ho⟩ := hn
    obtain ⟨a, ha, hleft⟩ := hB o ho
    obtain ⟨b, hb, hright⟩ := hF o ho
    refine ⟨o, ho, ?_⟩
    intro r hr
    obtain ⟨w, z, hw, hz', hm, hw', hz''⟩ := A.opposite (hi ho) hne (hz o ho)
      (min r (min a b)) (lt_min hr (lt_min ha hb))
    obtain ⟨hwr, hwa⟩ := lt_min_iff.mp hw
    obtain ⟨hzr, hzb⟩ := lt_min_iff.mp hz'
    exact ⟨w, hleft w (lt_min_iff.mp hwa).1 hw', z, hright z (lt_min_iff.mp hzb).2 hz'',
      hwr, hzr, hm, hw'⟩
  · intro z hzs
    exact A.together (hi hzs) hne (A.attends hB hzs) (A.attends hF hzs)

end GilbertPollak.Plane.Atlas
end
end

/-! ## WallTube -/
section
/-!
An open straight wall is the full inverse image of its supporting line
in a suitable intrinsic neighborhood. The neighborhood excludes other
sheets of the development above this line. Its radius can shrink toward
either endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Metric Set

variable {D : Type} [MetricSpace D] (A : Atlas D) {S : Set D} {p q x : D} {v : ℂ}

theorem wall_linear (h : A.Wall S p q) :
    IsPreconnected S ∧ p ∈ closure S ∧ q ∈ closure S ∧ A.dev p ≠ A.dev q := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  have lt := L.bounds.1.trans L.bounds.2
  have cont : ContinuousOn L.move (Icc L.lo L.hi) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, ?_⟩
    intro t ht hts
    rw [Real.dist_eq] at hts
    exact (L.length t ht s hs).trans_lt hts
  have incl (t : ℝ) (ht : t ∈ Icc L.lo L.hi) :
      L.move t ∈ closure (L.move '' Ioo L.lo L.hi) := by
    apply ((cont t ht).mono Ioo_subset_Icc_self).mem_closure_image
    rwa [closure_Ioo lt.ne]
  have hl : L.lo ∈ Icc L.lo L.hi := ⟨le_rfl, lt.le⟩
  have hr : L.hi ∈ Icc L.lo L.hi := ⟨lt.le, le_rfl⟩
  refine ⟨isPreconnected_Ioo.image _ (cont.mono Ioo_subset_Icc_self), incl _ hl, incl _ hr, ?_⟩
  rw [L.straight _ hl, L.straight _ hr]
  intro he
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  exact lt.ne (smul_left_injective ℝ hne (add_left_cancel he))

/-- In the frame of the line, vanishing of the endpoint determinant
exactly specifies the transverse coordinate. -/
private theorem line_test (L : A.Line x v) (w : ℂ) :
    wedge (A.dev (L.move L.hi) - A.dev (L.move L.lo)) (w - A.dev (L.move L.lo)) = 0 ↔
      wedge v w = wedge v (A.dev x) := by
  have lt := L.bounds.1.trans L.bounds.2
  rw [L.straight L.lo ⟨le_rfl, lt.le⟩, L.straight L.hi ⟨lt.le, le_rfl⟩]
  have he : wedge (A.dev x + L.hi • v - (A.dev x + L.lo • v))
      (w - (A.dev x + L.lo • v)) =
      (L.hi - L.lo) * (wedge v w - wedge v (A.dev x)) := by
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he, mul_eq_zero, or_iff_right (sub_ne_zero.mpr lt.ne'), sub_eq_zero]

/-- An interior wall point has a neighborhood in which a point on the
developed line must lie on the same lift. The longitudinal difference
recovers the change of line parameter. -/
private theorem line_near (L : A.Line x v) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo L.lo L.hi) :
    ∃ r > 0, ∀ y ∈ ball (L.move t) r, wedge v (A.dev y) = wedge v (A.dev x) →
      y ∈ L.move '' Ioo L.lo L.hi := by
  obtain ⟨R, hR, _, hchart, _⟩ := A.chart _ (L.interior t ht.1 ht.2)
  have ht' := Ioo_subset_Icc_self ht
  let r := min R (min (t - L.lo) (L.hi - t))
  have hr : 0 < r := lt_min hR (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  refine ⟨r, hr, ?_⟩
  intro y hy hw
  have hyR : y ∈ ball (L.move t) R := ball_subset_ball (min_le_left _ _) hy
  let s := dot v (A.dev y) - dot v (A.dev x)
  have distance : |s-t| = dist y (L.move t) := by
    apply (sq_eq_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, ← hchart y hyR _ (mem_ball_self hR), sub_dist hv,
      L.straight _ ht', (dot_move _ hv t).1, (dot_move _ hv t).2, hw]
    unfold s
    ring
  have hd : |s-t| < r := distance.trans_lt hy
  obtain ⟨hdR, hδ⟩ := lt_min_iff.mp hd
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  have hs : s ∈ Ioo L.lo L.hi := by
    constructor <;> linarith [(abs_lt.mp h₁).1, (abs_lt.mp h₂).2]
  have hs' := Ioo_subset_Icc_self hs
  have hsR : L.move s ∈ ball (L.move t) R := (L.length _ hs' _ ht').trans_lt hdR
  refine ⟨s, hs, ?_⟩
  apply dist_eq_zero.mp
  rw [← hchart _ hsR _ hyR, L.straight _ hs']
  have he := sub_dist hv (A.dev (L.move s)) (A.dev y)
  rw [L.straight _ hs', (dot_move _ hv s).1, (dot_move _ hv s).2, hw,
    show dot v (A.dev x) + s = dot v (A.dev y) by unfold s; ring] at he
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] using he

theorem wall_tube (h : A.Wall S p q) :
    ∃ V : Set D, IsOpen V ∧ S ⊆ V ∧ V ⊆ {x | A.inside x} ∧
      ∀ z ∈ V, (z ∈ S ↔ wedge (A.dev q - A.dev p) (A.dev z - A.dev p) = 0) := by
  obtain ⟨x, v, hv, L, rfl, rfl, rfl⟩ := h
  let U := {z | wedge v (A.dev z) = wedge v (A.dev x) → z ∈ L.move '' Ioo L.lo L.hi}
  refine ⟨{z | A.inside z} ∩ interior U, A.interior_open.inter isOpen_interior,
    ?_, inter_subset_left, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hnear⟩ := A.line_near L hv ht
    have hsub : ball (L.move t) r ⊆ U := fun y hy => hnear y hy
    exact ⟨L.interior t ht.1 ht.2, interior_maximal hsub isOpen_ball (mem_ball_self hr)⟩
  · intro z hz
    rw [A.line_test L]
    refine ⟨?_, interior_subset hz.2⟩
    rintro ⟨t, ht, rfl⟩
    rw [L.straight _ (Ioo_subset_Icc_self ht)]
    exact (dot_move _ hv t).2

end GilbertPollak.Plane.Atlas
end
end

/-! ## TraceSum -/
section
/-! The boundary term of a lift follows from local circular links.
Subtracting the test value at q removes any need for a second sign convention. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Finset
open scoped Classical
variable {W : Type} [Fintype W] {D : Type} [MetricSpace D] {A : Atlas D}
  {M : Finset D} {S : Set D}

theorem corner_sum {K : Type} [Fintype K] (start stop : W ≃ K) (f : W → ℤ)
    (p q : K) (first : f (start.symm p) = 0 ∧ f (stop.symm p) = 1)
    (others : ∀ m, m ≠ p → m ≠ q → f (start.symm m) = f (stop.symm m)) (χ : K → ℤ) :
    ∑ w, (χ (start w) - χ (stop w)) * f w = χ q - χ p := by
  let ψ := fun m => χ m - χ q
  calc
    _ = ∑ w, (ψ (start w) * f w - ψ (stop w) * f w) := by
      exact sum_congr rfl fun w _ => by unfold ψ; ring
    _ = ∑ m, (ψ m * f (start.symm m) - ψ m * f (stop.symm m)) := by
      rw [sum_sub_distrib,sum_sub_distrib,← Equiv.sum_comp start.symm,← Equiv.sum_comp stop.symm
        (fun w => ψ (stop w) * f w)]
      simp
    _ = χ q - χ p := by
      rw [sum_eq_single_of_mem p (mem_univ p)]
      · simp [first.1,first.2,ψ]
      intro m _ hp
      by_cases h : m = q
      · simp [ψ,h]
      rw [others m hp h,sub_self]

theorem Atlas.Jump.crossing {p q : D} (J : A.Jump S p q) (wall : A.Wall S p q)
    (o : D) (ho : o ∈ S) :
    ∃ r > 0, ∀ w z, dist w o < r → dist z o < r →
      A.inside w → A.inside z → A.dev w + A.dev z = 2 * A.dev o → A.LeftAt p q w →
      J.value w - J.value z = 1 := by
  obtain ⟨V,_,sub,_,hs⟩ := A.wall_tube wall
  obtain ⟨r,hr,h⟩ := J.left o ho
  obtain ⟨s,hs',h'⟩ := J.right o ho
  refine ⟨min r s,lt_min hr hs',?_⟩
  intro w z hw hz hi hj he hl
  have hrz : A.LeftAt q p z := by
    rw [A.left_flip]
    have h₀ := (hs o (sub ho)).mp ho
    have hh : wedge (A.dev q - A.dev p) (A.dev w - A.dev p) +
        wedge (A.dev q - A.dev p) (A.dev z - A.dev p) =
        2 * wedge (A.dev q - A.dev p) (A.dev o - A.dev p) := by
      rw [show A.dev z = 2 * A.dev o - A.dev w from eq_sub_of_add_eq' he,two_mul (A.dev o)]
      simp only [wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
      ring
    unfold Atlas.LeftAt at hl
    linarith
  rw [h w (lt_min_iff.mp hw).1 hl hi,h' z (lt_min_iff.mp hz).2 hrz hj,sub_zero]

theorem separation_of_jump {p q : ↥M} (wall : A.Wall S p q) (J : A.Jump S p q)
    (start stop : W ≃ ↥M) (side : ∀ w, A.Arc (start w) (stop w))
    (mid : W → D) (hm : ∀ w, mid w ∈ (side w).side)
    (free : ∀ w z, z ∈ (side w).side → z ∉ M)
    (boundary : ∀ m ∈ M, ¬ A.inside m)
    (corners : ∀ m : ↥M, A.Corner m (side (start.symm m)).side (side (stop.symm m)).side) :
    Nonempty (Separation A S p q start stop mid) := by
  have ht (w : W) : ∃ k, J.Trace (side w).side k :=
    J.trace wall (side w)
      (fun z hz e => free w z hz (e.symm ▸ p.property))
      (fun z hz e => free w z hz (e.symm ▸ q.property))
  choose f hf using ht
  refine ⟨⟨J.value,J.stable,J.crossing wall,f,?_,fun w => hf w _ (hm w)⟩⟩
  apply corner_sum start stop f p q
  · exact J.corner_start wall (corners p) (hf _) (hf _)
  · intro m hp hq
    exact J.corner_away wall (corners m) (boundary _ m.property)
      (fun he => hp (Subtype.ext he)) (fun he => hq (Subtype.ext he)) (hf _) (hf _)

end GilbertPollak.Plane
end
end

/-! ## Cocycle -/
section
/-!
An integer cocycle on a two-set open cover.

First split the data over the reals using a cutoff constant on open
neighborhoods of the complementary closed sets. This works even for
unbounded data. The two real functions agree modulo one, so they give
a single continuous circle-valued map. Subtracting a global lift gives
integer-valued functions continuous on the respective open sets.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set

private theorem split_real {X : Type*} [MetricSpace X]
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (f : X → ℝ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ a b : X → ℝ, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x, a x - b x = f x := by
  have hsub : Vᶜ ⊆ U := fun x hx => (cover x).resolve_right hx
  obtain ⟨W, hw, hw₀, hw₁⟩ := normal_exists_closure_subset hv.isClosed_compl hu hsub
  have hsub' : Uᶜ ⊆ (closure W)ᶜ := compl_subset_compl.mpr hw₁
  obtain ⟨Z, hz, hz₀, hz₁⟩ :=
    normal_exists_closure_subset hu.isClosed_compl isClosed_closure.isOpen_compl hsub'
  have hd : Disjoint (closure W) (closure Z) :=
    disjoint_left.mpr fun _ h h' => hz₁ h' h
  obtain ⟨φ, hzero, hone, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hd
  let a (x : X) := φ x * f x
  let b (x : X) := (φ x - 1) * f x
  refine ⟨a, b, ?_, ?_, ?_⟩
  · apply hu.continuousOn_iff.mpr
    intro x hx
    by_cases h : x ∈ V
    · exact φ.continuous.continuousAt.mul (hf.continuousAt ((hu.inter hv).mem_nhds ⟨hx, h⟩))
    have hc : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
    refine hc.congr ((Filter.eventually_mem_set.mpr (hw.mem_nhds (hw₀ h))).mono ?_)
    intro y hy
    have he : φ y = 0 := hzero (subset_closure hy)
    simp [a, he]
  · apply hv.continuousOn_iff.mpr
    intro x hx
    by_cases h : x ∈ U
    · exact (φ.continuous.continuousAt.sub continuousAt_const).mul
        (hf.continuousAt ((hu.inter hv).mem_nhds ⟨h, hx⟩))
    have hc : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
    refine hc.congr ((Filter.eventually_mem_set.mpr (hz.mem_nhds (hz₀ h))).mono ?_)
    intro y hy
    have he : φ y = 1 := hone (subset_closure hy)
    simp [b, he]
  · intro x
    unfold a b
    rw [sub_mul, one_mul, sub_sub_cancel]

def CircleLift (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → AddCircle (1 : ℝ), Continuous f → ∃ g : X → ℝ, Continuous g ∧
    ∀ x, (g x : AddCircle (1 : ℝ)) = f x

theorem circle_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : CircleLift X := by
  intro f hf
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨z,hz⟩ := Quotient.exists_rep (f x₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts ⟨f,hf⟩ x₀ z hz
  exact ⟨F,F.continuous,fun x => congrFun hF x⟩

/-- An integer transition on a two-set cover is a coboundary if all
circle-valued maps have real lifts. -/
theorem open_cocycle_of_lift {X : Type*} [MetricSpace X] (lift : CircleLift X)
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V) (f : X → ℤ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ g h : X → ℤ, ContinuousOn g U ∧ ContinuousOn h V ∧
      ∀ x ∈ U ∩ V, g x - h x = f x := by
  have emb := Int.isClosedEmbedding_coe_real.isEmbedding
  have hf' : ContinuousOn (fun x => (f x : ℝ)) (U ∩ V) := emb.continuousOn_iff.mp hf
  obtain ⟨a, b, ha, hb, hab⟩ := split_real U V hu hv cover _ hf'
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
  have he (x : X) : q (a x) = q (b x) := by
    apply sub_eq_zero.mp
    unfold q
    rw [← AddCircle.coe_sub, hab, AddCircle.coe_eq_zero_iff]
    exact ⟨f x, by rw [zsmul_eq_mul, mul_one]⟩
  have hcont : Continuous (q ∘ a) := by
    have hU := cov.continuous.comp_continuousOn ha
    have hV : ContinuousOn (q ∘ a) V :=
      (cov.continuous.comp_continuousOn hb).congr (fun x _ => he x)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (cover x).elim (fun hx => hU.continuousAt (hu.mem_nhds hx))
      (fun hx => hV.continuousAt (hv.mem_nhds hx))
  obtain ⟨F, hcF, hF⟩ := lift (q ∘ a) hcont
  have integral (x : X) : ∃ n : ℤ, (n : ℝ) = a x - F x := by
    have heq : q (F x) = q (a x) := hF x
    have hzero : q (a x - F x) = 0 := by
      unfold q at heq ⊢
      rw [AddCircle.coe_sub, heq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    exact ⟨n, by rwa [zsmul_eq_mul, mul_one] at hn⟩
  choose g hg using integral
  refine ⟨g, fun x => g x - f x, ?_, ?_, fun _ _ => sub_sub_cancel _ _⟩
  · apply emb.continuousOn_iff.mpr
    exact (ha.sub hcF.continuousOn).congr (fun x _ => hg x)
  · apply emb.continuousOn_iff.mpr
    refine (hb.sub hcF.continuousOn).congr ?_
    intro x _
    change ((g x - f x : ℤ) : ℝ) = b x - F x
    rw [Int.cast_sub, hg, sub_right_comm, ← hab, sub_sub_cancel]

theorem open_cocycle {X : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V) (f : X → ℤ) (hf : ContinuousOn f (U ∩ V)) :
    ∃ g h : X → ℤ, ContinuousOn g U ∧ ContinuousOn h V ∧
      ∀ x ∈ U ∩ V, g x - h x = f x :=
  open_cocycle_of_lift circle_lift U V hu hv cover f hf

end GilbertPollak.Plane
end
end

/-! ## LiftJump -/
section
/-!
A normalized jump across one open chord.

Use the complement of the chord and an intrinsic tube as an open cover
of the disk interior. The sign of the transverse coordinate gives an
integer transition on the overlap. Its two local lifts differ by that
transition. The lift on the tube is constant along the chord, which
allows one normalization on the whole chord.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric

private theorem indicator_continuous {X : Type} [TopologicalSpace X] {T : Set X}
    (W : X → ℝ) (hc : Continuous W) (hn : ∀ x ∈ T, W x ≠ 0) :
    ContinuousOn (fun x => if 0 < W x then (1 : ℤ) else 0) T := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have ht := tendsto_order.mp (hc.continuousAt (x := x)).tendsto
  rcases lt_or_gt_of_ne (hn x hx) with h | h
  · have h₀ : ContinuousAt (fun _ : X => (0 : ℤ)) x := continuousAt_const
    exact h₀.congr ((ht.2 0 h).mono (fun _ hy => (ite_eq_right hy.not_gt).symm))
  · have h₁ : ContinuousAt (fun _ : X => (1 : ℤ)) x := continuousAt_const
    exact h₁.congr ((ht.1 0 h).mono (fun _ hy => (ite_eq_left hy).symm))

/-- Convert a continuous integer label on an open part of the subtype
to a function on the ambient metric space, locally constant on that part. -/
private theorem ambient_label {D : Type} [MetricSpace D] {I W : Set D}
    (ho : IsOpen W) (hi : W ⊆ I) (G : I → ℤ)
    (hc : ContinuousOn G (((↑) : I → D) ⁻¹' W)) :
    ∃ g : D → ℤ, (∀ x : I, g x.val = G x) ∧
      ∀ x ∈ W, ∃ r > 0, ∀ y ∈ ball x r, y ∈ W ∧ g y = g x := by
  classical
  let g (x : D) := if h : x ∈ I then G ⟨x, h⟩ else 0
  have he (x : I) : g x.val = G x := by simp [g, x.property]
  refine ⟨g, he, ?_⟩
  intro x hx
  let x' : I := ⟨x, hi hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨d, hd, hnear⟩ := Metric.continuousOn_iff.mp hc x' hx 1 zero_lt_one
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro y hy
  obtain ⟨hyr, hyd⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hw := hball (mem_ball.mpr hyr)
  let y' : I := ⟨y, hi hw⟩
  have heq : G y' = G x' := by
    by_contra hn
    exact (hnear y' hw hyd).not_ge (Int.pairwise_one_le_dist hn)
  exact ⟨hw, (he y').trans (heq.trans (he x').symm)⟩

/-- A simply connected and locally path connected interior admits a
crossing number for each open wall, equal to one just to its left
and zero just to its right. -/
theorem jump_of_lift {D : Type} [MetricSpace D] (A : Atlas D)
    (lift : CircleLift {x | A.inside x})
    {S : Set D} {p q : D} (h : A.Wall S p q) : Nonempty (A.Jump S p q) := by
  let I := {x | A.inside x}
  let U := I \ S
  obtain ⟨V, hv, hSV, hVI, test⟩ := A.wall_tube h
  have hu : IsOpen U := by
    have hh := remainder_open (S := fun _ : Unit => S) (p := fun _ => p)
      (q := fun _ => q) (fun _ => h)
    simpa only [remainder, U, I, iUnion_const] using hh
  let W (z : D) := wedge (A.dev q - A.dev p) (A.dev z - A.dev p)
  have hc : Continuous W := by
    have ht : Continuous (fun z => A.dev z - A.dev p) := A.continuous.sub continuous_const
    exact (continuous_const.mul (Complex.continuous_im.comp ht)).sub
      (continuous_const.mul (Complex.continuous_re.comp ht))
  let U' := ((↑) : I → D) ⁻¹' U
  let V' := ((↑) : I → D) ⁻¹' V
  have cover (x : I) : x ∈ U' ∨ x ∈ V' := by
    by_cases hs : x.val ∈ S
    · exact .inr (hSV hs)
    · exact .inl ⟨x.property, hs⟩
  let f (x : I) := if 0 < W x.val then (1 : ℤ) else 0
  have hf : ContinuousOn f (U' ∩ V') := by
    apply indicator_continuous (fun x : I => W x.val) (hc.comp continuous_subtype_val)
    intro x hx he
    exact hx.1.2 ((test _ hx.2).mpr he)
  obtain ⟨G, H, hG, hH, hdiff⟩ := open_cocycle_of_lift lift U' V'
    (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val) cover f hf
  obtain ⟨g, hg, hgu⟩ := ambient_label hu (show U ⊆ I from fun _ hx => hx.1) G hG
  obtain ⟨k, hk, hkv⟩ := ambient_label hv hVI H hH
  have difference (z : D) (hz : z ∈ U) (hz' : z ∈ V) :
      g z - k z = if 0 < W z then (1 : ℤ) else 0 := by
    let z' : I := ⟨z, hz.1⟩
    exact (congrArg₂ (· - ·) (hg z') (hk z')).trans (hdiff z' ⟨hz, hz'⟩)
  obtain ⟨a, ha⟩ := wall_nonempty h
  have constant (z : D) (hz : z ∈ S) : k z = k a := by
    apply eq_on_preconnected (A.wall_linear h).1 k _ hz ha
    intro x hx
    obtain ⟨r, hr, hnear⟩ := hkv x (hSV hx)
    exact ⟨r, hr, fun y hy _ => (hnear y hy).2⟩
  have near (z : D) (hz : z ∈ S) :
      ∃ r > 0, ∀ w ∈ ball z r, W w ≠ 0 →
        g w - k a = if 0 < W w then (1 : ℤ) else 0 := by
    obtain ⟨r, hr, hnear⟩ := hkv z (hSV hz)
    refine ⟨r, hr, ?_⟩
    intro w hw hn
    obtain ⟨hwV, he⟩ := hnear w hw
    have hwU : w ∈ U := ⟨hVI hwV, mt (test w hwV).mp hn⟩
    rw [← constant z hz, ← he]
    exact difference w hwU hwV
  refine ⟨⟨fun x => g x - k a, ?_, ?_, ?_⟩⟩
  · intro x hi hs
    obtain ⟨r, hr, hnear⟩ := hgu x ⟨hi, hs⟩
    exact ⟨r, hr, fun y hy _ _ => congrArg (· - k a) (hnear y hy).2⟩
  · intro z hz
    obtain ⟨r, hr, hnear⟩ := near z hz
    refine ⟨r, hr, ?_⟩
    intro w hw hl _
    have hp : 0 < W w := hl
    exact (hnear w hw hp.ne').trans (ite_eq_left hp)
  · intro z hz
    obtain ⟨r, hr, hnear⟩ := near z hz
    refine ⟨r, hr, ?_⟩
    intro w hw hl _
    have hn : W w < 0 := (A.left_flip p q w).mp hl
    exact (hnear w hw hn.ne).trans (ite_eq_right hn.not_gt)

theorem jump_exists {D : Type} [MetricSpace D] (A : Atlas D)
    [SimplyConnectedSpace {x | A.inside x}] [LocallyPathConnectedSpace {x | A.inside x}]
    {S : Set D} {p q : D} (h : A.Wall S p q) : Nonempty (A.Jump S p q) :=
  A.jump_of_lift circle_lift h

end GilbertPollak.Plane.Atlas
end
end

/-! ## DartMatch -/
section
/-!
Reconstructing incidence from the integer boundary identity.

An exterior dual leaf and the closing dart of its gap have the same
label. At each pair (mark, label), the integer identity forces the
incoming and outgoing dart counts to agree. Matching these finite
fibers gives a permutation. There is no finiteness assumption on the
ambient types of marks or dual nodes.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Network
open Finset
open scoped Classical

variable {V A I : Type*} {n : ℕ} (G : Network V A I n)

private def label : V ⊕ ℕ → V ⊕ ℕ
  | .inl f => if h : ∃ i, G.exterior f i then .inr (Classical.choose h) else .inl f
  | .inr i => .inr i

private theorem label_gap
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (x : V ⊕ ℕ) (i : ℕ) (hx : G.onGap x i) : G.label x = .inr i := by
  cases x with
  | inl f =>
    have h : ∃ j, G.exterior f j := ⟨i, hx⟩
    simp only [label, dite_eq_left h]
    exact congrArg Sum.inr (unique f _ _ (Classical.choose_spec h) hx)
  | inr j => exact congrArg Sum.inr (show j = i from hx)

private def belongs (x : V ⊕ ℕ) : V ⊕ ℕ → Prop
  | .inl f => x = .inl f
  | .inr j => G.onGap x j

private theorem belongs_label (x : V ⊕ ℕ) : G.belongs x (G.label x) := by
  cases x with
  | inl f =>
    simp only [label]
    split
    · next h => exact Classical.choose_spec h
    · rfl
  | inr i => rfl

private theorem compatible (x y : V ⊕ ℕ) (e : G.label x = G.label y) :
    x = y ∨ ∃ j, G.onGap x j ∧ G.onGap y j := by
  have hx := G.belongs_label x
  have hy := G.belongs_label y
  rw [← e] at hy
  cases h : G.label x with
  | inl f =>
    rw [h] at hx hy
    exact Or.inl (Eq.trans hx (Eq.symm hy))
  | inr j =>
    rw [h] at hx hy
    exact Or.inr ⟨j, hx, hy⟩

private def pairing (χ : A → ℤ) (w : V ⊕ ℕ → ℤ) : ℤ :=
  ∑ d : G.Dart, (χ (G.dartFrom d) - χ (G.dartTo d)) * w (G.dartFace d)

/-- In the sum on all darts, the extra closing dart cancels the
boundary term selected by the potential. -/
private theorem pairing_delta (h : G.Stokes)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (χ : A → ℤ) (k : ℕ) (hk : k ≤ n) (w : V ⊕ ℕ → ℤ)
    (hw : ∀ x j, G.onGap x j → j ≤ n → w x = if k = j then 1 else 0) :
    G.pairing χ w = 0 := by
  have H := h k hk χ (fun f => w (.inl f))
    (fun f j hf => hw (.inl f) j hf (bound f j hf))
  have he : ∑ e : ↥G.edges,
      ((χ (G.source e) - χ (G.target e)) * w (.inl (G.left e)) +
       (χ (G.target e) - χ (G.source e)) * w (.inl (G.right e))) =
      χ (G.original (nextMark n k)) - χ (G.original k) := by
    rw [← H, ← sum_coe_sort (s := G.edges)]
    refine sum_congr rfl ?_
    intro e _
    ring
  unfold pairing
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib]
  simp only [dartFrom, dartTo, dartFace]
  let t : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [he, sum_eq_single_of_mem t (mem_univ t)]
  · rw [hw (.inr t.val) k rfl hk]
    simp only [t, ↓reduceIte]
    ring
  · intro j _ hj
    have hkj : k ≠ j.val := fun e => hj (Fin.ext e.symm)
    rw [hw (.inr j.val) j.val rfl (Nat.le_of_lt_succ j.isLt)]
    simp [hkj]

private def test (v x : V ⊕ ℕ) : ℤ := if G.label x = v then 1 else 0

private theorem test_gap
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (k : ℕ) (x : V ⊕ ℕ) (j : ℕ) (hx : G.onGap x j) :
    G.test (.inr k) x = if k = j then 1 else 0 := by
  simp [test, G.label_gap unique x j hx, eq_comm]

/-- A label away from the boundary can be tested by adding its indicator
to the selector of gap zero and subtracting the unmodified identity. -/
private theorem pairing_test (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (χ : A → ℤ) (v : V ⊕ ℕ) : G.pairing χ (G.test v) = 0 := by
  by_cases hv : ∃ k, k ≤ n ∧ v = .inr k
  · obtain ⟨k, hk, rfl⟩ := hv
    exact G.pairing_delta h bound χ k hk _ (fun x j hx _ => G.test_gap unique k x j hx)
  let z := G.test (.inr 0)
  have hz : G.pairing χ z = 0 :=
    G.pairing_delta h bound χ 0 (Nat.zero_le n) _ (fun x j hx _ => G.test_gap unique 0 x j hx)
  have ht : G.pairing χ (fun x => G.test v x + z x) = 0 := by
    apply G.pairing_delta h bound χ 0 (Nat.zero_le n)
    intro x j hx hj
    have ne : Sum.inr j ≠ v := fun e => hv ⟨j, hj, e.symm⟩
    have zero : G.test v x = 0 := by simp [test, G.label_gap unique x j hx, ne]
    rw [zero, zero_add]
    exact G.test_gap unique 0 x j hx
  have he : G.pairing χ (fun x => G.test v x + z x) =
      G.pairing χ (G.test v) + G.pairing χ z := by
    simp only [pairing, mul_add, sum_add_distrib]
  rwa [he, hz, add_zero] at ht

private def key (mark : G.Dart → A) (d : G.Dart) : A × (V ⊕ ℕ) :=
  (mark d, G.label (G.dartFace d))

private theorem count_key (mark : G.Dart → A) (m : A) (v : V ⊕ ℕ) :
    ∑ d : G.Dart, (if mark d = m then (1 : ℤ) else 0) * G.test v (G.dartFace d) =
      (Fintype.card {d // G.key mark d = (m,v)} : ℤ) := by
  rw [Fintype.card_subtype, natCast_card_filter]
  refine sum_congr rfl ?_
  intro d _
  by_cases hd : mark d = m <;> simp [key, test, hd]

/-- The two indicators count occurrences of a single (mark, label) pair. -/
private theorem equal_fibers (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n)
    (z : A × (V ⊕ ℕ)) :
    Fintype.card {d // G.key G.dartTo d = z} =
      Fintype.card {d // G.key G.dartFrom d = z} := by
  rcases z with ⟨m, v⟩
  have H := G.pairing_test h unique bound (fun x => if x = m then 1 else 0) v
  simp only [pairing, sub_mul, sum_sub_distrib] at H
  rw [G.count_key G.dartFrom m v, G.count_key G.dartTo m v] at H
  exact_mod_cast (sub_eq_zero.mp H).symm

/-- If the exterior leaves have unambiguous in-range gap labels, Stokes
provides a combinatorial successor permutation of all darts. -/
theorem incidence_of_stokes (h : G.Stokes)
    (unique : ∀ f i j, G.exterior f i → G.exterior f j → i = j)
    (bound : ∀ f i, G.exterior f i → i ≤ n) : G.Incidence := by
  let e (z : A × (V ⊕ ℕ)) :
      {d // G.key G.dartTo d = z} ≃ {d // G.key G.dartFrom d = z} :=
    Fintype.equivOfCardEq (G.equal_fibers h unique bound z)
  let σ := Equiv.ofFiberEquiv e
  refine ⟨σ, fun d => ?_⟩
  have he : G.key G.dartTo d = G.key G.dartFrom (σ d) := (Equiv.ofFiberEquiv_map e d).symm
  exact ⟨congrArg Prod.fst he, G.compatible _ _ (congrArg Prod.snd he)⟩

end GilbertPollak.Network
end
end
