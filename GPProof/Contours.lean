module

public import GPProof.Walls

/-!
# Cuts, obstacles and the construction of bank paths
-/

@[expose] public section

/-! ## Forest -/
section
/-!
Separating potentials imply the rooted dual hypothesis.

Choose a representative in each component and count the edge cuts
separating a vertex from that representative. This works even if the
ambient vertex type is infinite or contains isolated vertices.
-/
set_option autoImplicit false

namespace GilbertPollak.Network
open Finset

variable {V A I : Type*} {n : ℕ}

/-- Use all edge-constant integer colorings to specify a component.
The only facts needed about the chosen representative are that it is
shared across each edge and that it preserves every such coloring. -/
private theorem component_roots (G : Network V A I n) :
    ∃ root : V → V, (∀ e ∈ G.edges, root (G.left e) = root (G.right e)) ∧
      ∀ x (f : V → ℤ), (∀ e ∈ G.edges, f (G.left e) = f (G.right e)) →
        f (root x) = f x := by
  let C (x : V) := {y : V | ∀ f : V → ℤ, (∀ e ∈ G.edges, f (G.left e) = f (G.right e)) →
    f y = f x}
  have hC (x : V) : (C x).Nonempty := ⟨x, fun _ _ => rfl⟩
  let pick (S : {s : Set V // s.Nonempty}) : V := Classical.choose S.2
  refine ⟨fun x => pick ⟨C x, hC x⟩, ?_, ?_⟩
  · intro e he
    apply congrArg pick
    apply Subtype.ext
    change C (G.left e) = C (G.right e)
    ext z
    exact ⟨fun h f hf => (h f hf).trans (hf e he),
      fun h f hf => (h f hf).trans (hf e he).symm⟩
  · intro x
    exact (show pick ⟨C x, hC x⟩ ∈ C x from Classical.choose_spec (hC x))

/-- Every edge can be separated by a coloring that is constant across all
other edges. Orient each such edge toward its component representative. -/
theorem rooted_of_separable (G : Network V A I n)
    (sep : ∀ e ∈ G.edges, ∃ f : V → ℤ, f (G.left e) - f (G.right e) = 1 ∧
      ∀ d ∈ G.edges, d ≠ e → f (G.left d) = f (G.right d)) :
    G.RootedDual := by
  classical
  obtain ⟨root, shared, invariant⟩ := component_roots G
  choose! f hf using sep
  -- On the component of e the separating coloring takes only the
  -- two values seen at its endpoints. Test the product of the differences.
  have side (e : I) (he : e ∈ G.edges) :
      f e (root (G.left e)) = f e (G.left e) ∨ f e (root (G.left e)) = f e (G.right e) := by
    let g (y : V) := (f e y - f e (G.left e)) * (f e y - f e (G.right e))
    have hc (d : I) (hd : d ∈ G.edges) : g (G.left d) = g (G.right d) := by
      by_cases h : d = e
      · subst d
        simp [g]
      · simp only [g, (hf e he).2 d hd h]
    have hz : g (root (G.left e)) = 0 := (invariant _ g hc).trans (by simp [g])
    simpa only [g, mul_eq_zero, sub_eq_zero] using hz
  let up (x : V) (e : I) := e ∈ G.edges ∧ (x = G.left e ∨ x = G.right e) ∧
    f e x ≠ f e (root x)
  -- If two distinct incident edges both led toward the root, the product
  -- below would be zero at x and nonzero at its root, yet edge-constant.
  have unique {x : V} {e d : I} (he : up x e) (hd : up x d) : e = d := by
    by_contra hne
    let g (y : V) := (f e y - f e x) * (f d y - f d x)
    have hc (j : I) (hj : j ∈ G.edges) : g (G.left j) = g (G.right j) := by
      dsimp only [g]
      by_cases hje : j = e
      · subst j
        have hde := (hf d hd.1).2 e he.1 hne
        have hz : f d (G.left e) = f d x := by
          rcases he.2.1 with h | h
          · rw [h]
          · rw [h, hde]
        rw [← hde, hz, sub_self, mul_zero, mul_zero]
      by_cases hjd : j = d
      · subst j
        have hed := (hf e he.1).2 d hd.1 (Ne.symm hne)
        have hz : f e (G.left d) = f e x := by
          rcases hd.2.1 with h | h
          · rw [h]
          · rw [h, hed]
        rw [← hed, hz, sub_self, zero_mul, zero_mul]
      rw [(hf e he.1).2 j hj hje, (hf d hd.1).2 j hj hjd]
    have hn : g (root x) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr he.2.2.symm) (sub_ne_zero.mpr hd.2.2.symm)
    exact hn ((invariant x g hc).trans (by simp [g]))
  have parent_exists (x : V) :
      ∃ y : V, ∀ e, up x e → y = if x = G.left e then G.right e else G.left e := by
    by_cases h : ∃ e, up x e
    · obtain ⟨e, he⟩ := h
      refine ⟨if x = G.left e then G.right e else G.left e, ?_⟩
      intro d hd
      rw [unique hd he]
    · exact ⟨x, fun e he => (h ⟨e, he⟩).elim⟩
  choose parent hp using parent_exists
  let flag (x : V) (e : I) : ℕ := if f e x = f e (root x) then 0 else 1
  let depth (x : V) := ∑ d ∈ G.edges, flag x d
  refine ⟨parent, depth, ?_⟩
  intro e he
  have hne : f e (G.left e) ≠ f e (G.right e) := by
    have := (hf e he).1
    omega
  have hends : G.left e ≠ G.right e := fun h => hne (congrArg (f e) h)
  -- In crossing e exactly one term of the depth sum changes.
  have decomp (x : V) : depth x = (∑ d ∈ G.edges.erase e, flag x d) + flag x e :=
    (sum_erase_add _ _ he).symm
  have rest : (∑ d ∈ G.edges.erase e, flag (G.left e) d) =
      ∑ d ∈ G.edges.erase e, flag (G.right e) d := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hdne, hd⟩ := mem_erase.mp hd
    dsimp only [flag]
    rw [(hf d hd).2 e he hdne.symm, shared e he]
  rcases side e he with hL | hR
  · have hu : up (G.right e) e :=
      ⟨he, Or.inr rfl, by rw [← shared e he, hL]; exact hne.symm⟩
    right
    refine ⟨(hp _ _ hu).trans (ite_eq_right hends.symm), ?_⟩
    have hl : flag (G.left e) e = 0 := ite_eq_left hL.symm
    have hr : flag (G.right e) e = 1 := ite_eq_right hu.2.2
    rw [decomp, decomp, rest, hl, hr, add_zero]
  · have hu : up (G.left e) e :=
      ⟨he, Or.inl rfl, by rw [hR]; exact hne⟩
    left
    refine ⟨(hp _ _ hu).trans (ite_eq_left rfl), ?_⟩
    have hl : flag (G.left e) e = 1 := ite_eq_right hu.2.2
    have hr : flag (G.right e) e = 0 := ite_eq_left (by rw [← shared e he, hR])
    rw [decomp, decomp, rest, hl, hr, add_zero]

end GilbertPollak.Network
end

/-! ## CutAlgebra -/
section
/-!
A one-chord criterion. To integrate in the dual and to telescope around
every resulting face, it suffices to separate the two sides of each
chord individually. A separating function takes value one on the left,
zero on the right, and traces the boundary from the head to the tail.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V A E W : Type*} [Fintype E] [Fintype W] {n : ℕ}

structure CutSystem (V A E W : Type*) (n : ℕ) [Fintype E] [Fintype W] where
  orig : ℕ → A
  src : E → A
  dst : E → A
  left : E → V
  right : E → V
  start : W → A
  stop : W → A
  face : W → V
  gap : W → ℕ
  bound : ∀ w, gap w ≤ n
  total : ∀ χ : A → ℤ, ∑ w : W, (χ (start w) - χ (stop w)) = 0
  side : ∀ k ≤ n, ∀ χ : A → ℤ,
    ∑ w : W, (χ (start w) - χ (stop w)) * (if k = gap w then 1 else 0) =
      χ (orig k) - χ (orig (Network.nextMark n k))
  connected : ∀ f : V → ℤ, (∀ e, f (left e) = f (right e)) → ∀ v w, f v = f w
  sep : E → V → ℤ
  one : ∀ e, sep e (left e) - sep e (right e) = 1
  other : ∀ e d, d ≠ e → sep e (left d) = sep e (right d)
  boundary : ∀ e, ∀ χ : A → ℤ, ∑ w : W, (χ (start w)-χ (stop w)) * sep e (face w) =
    χ (dst e) - χ (src e)

namespace CutSystem
variable (C : CutSystem V A E W n)

def network (pos : A → ℂ) : Network (V ⊕ W) A (E ⊕ W) n where
  edges := univ
  source := Sum.elim C.src C.start
  target := Sum.elim C.dst C.stop
  left := Sum.elim (Sum.inl ∘ C.left) (Sum.inl ∘ C.face)
  right := Sum.elim (Sum.inl ∘ C.right) Sum.inr
  original := C.orig
  exterior := fun f j => match f with
    | Sum.inl _ => False
    | Sum.inr w => C.gap w = j
  length := fun e => dist (pos (Sum.elim C.src C.start e)) (pos (Sum.elim C.dst C.stop e))
  nonnegative := fun _ _ => dist_nonneg

theorem separate (pos : A → ℂ) (e : E ⊕ W) (_ : e ∈ (C.network pos).edges) :
    ∃ f : V ⊕ W → ℤ, f ((C.network pos).left e) - f ((C.network pos).right e) = 1 ∧
      ∀ d ∈ (C.network pos).edges, d ≠ e → f ((C.network pos).left d) = f ((C.network pos).right d) := by
  cases e with
  | inl e =>
    refine ⟨Sum.elim (C.sep e) (C.sep e ∘ C.face), C.one e, ?_⟩
    rintro (d|w) _ h
    · exact C.other e d (fun hd => h (congrArg Sum.inl hd))
    · rfl
  | inr w =>
    refine ⟨Sum.elim (fun _ => 0) (fun u => if u = w then -1 else 0), ?_, ?_⟩
    · simp [network]
    rintro (d|u) _ h
    · rfl
    · have h' : u ≠ w := fun hu => h (congrArg Sum.inr hu)
      simp [network,h']

theorem tree (pos : A → ℂ) : (C.network pos).RootedDual :=
  (C.network pos).rooted_of_separable (C.separate pos)

theorem expand [Nonempty V] (f : V → ℤ) :
    ∃ t : ℤ, ∀ v, f v = t + ∑ e, C.sep e v * (f (C.left e) - f (C.right e)) := by
  let g (v : V) := ∑ e, C.sep e v * (f (C.left e) - f (C.right e))
  have hg (d : E) : g (C.left d) - g (C.right d) = f (C.left d) - f (C.right d) := by
    unfold g
    rw [← sum_sub_distrib, sum_eq_single_of_mem d (mem_univ d)]
    · rw [← sub_mul,C.one,one_mul]
    intro e _ he
    rw [C.other e d (Ne.symm he),sub_self]
  let a := Classical.arbitrary V
  have H := C.connected (fun v => f v - g v) (fun d => by linarith [hg d])
  exact ⟨_, fun v => (sub_eq_iff_eq_add.mp (H v a))⟩

theorem telescope [Nonempty V] (f : V → ℤ) (χ : A → ℤ) :
    ∑ w, (χ (C.start w)-χ (C.stop w)) * f (C.face w) =
    ∑ e, (χ (C.dst e)-χ (C.src e)) * (f (C.left e) - f (C.right e)) := by
  obtain ⟨t,ht⟩ := C.expand f
  simp_rw [ht (C.face _), mul_add, mul_sum]
  rw [sum_add_distrib, ← sum_mul, C.total, zero_mul, zero_add, sum_comm]
  refine sum_congr rfl ?_
  intro e _
  simp_rw [← mul_assoc]
  rw [← sum_mul, C.boundary e χ]

theorem stokes [Nonempty V] (pos : A → ℂ) : (C.network pos).Stokes := by
  intro k hk χ ψ hψ
  let f (v : V) := ψ (.inl v)
  have he (w : W) : ψ (.inr w) = if k = C.gap w then 1 else 0 := hψ _ _ rfl
  change ∑ e : E ⊕ W, _ = _
  rw [Fintype.sum_sum_type]
  simp only [network,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,he]
  have H := C.telescope f χ
  have K : ∑ e, (χ (C.src e)-χ (C.dst e)) * (f (C.left e) - f (C.right e)) =
      -∑ w, (χ (C.start w)-χ (C.stop w)) * f (C.face w) := by
    rw [H,← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro e _
    ring
  change ∑ e, (χ (C.src e)-χ (C.dst e)) * (f (C.left e) - f (C.right e)) +
    ∑ w, (χ (C.start w)-χ (C.stop w)) * (f (C.face w) - (if k = C.gap w then 1 else 0)) = _
  rw [K]
  simp_rw [mul_sub (χ (C.start _) - χ (C.stop _))]
  rw [sum_sub_distrib,C.side k hk χ]
  ring

theorem incidence [Nonempty V] (pos : A → ℂ) : (C.network pos).Incidence := by
  apply (C.network pos).incidence_of_stokes (C.stokes pos)
  · rintro (v|w) i j h h'
    · exact False.elim h
    · exact (show C.gap w = i from h).symm.trans h'
  · rintro (v|w) i h
    · exact False.elim h
    · exact (show C.gap w = i from h) ▸ C.bound w

end CutSystem
end GilbertPollak
end
end

/-! ## Chopping -/
section
/-!
Derive the incidence and tree structure of a simultaneous cut from
individual chord separators. All faces below are actual components,
with no injectivity assumption on the development.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W E : Type} [Fintype W] [Fintype E] {M : Finset D} {rim : Rim B M}

structure Arrangement (H : Outline rim W) (E : Type) [Fintype E] where
  S : E → Set D
  p : E → ↥M
  q : E → ↥M
  wall : ∀ e, A.Wall (S e) (p e) (q e)
  dis : Pairwise fun i j => Disjoint (S i) (S j)

namespace Arrangement
variable {H : Outline rim W} (J : Arrangement H E)

def U := A.remainder J.S

theorem ho : IsOpen J.U := remainder_open J.wall

theorem hi : J.U ⊆ {x | A.inside x} := fun _ h => h.1

def bank (e : E) : A.BanksOfWall J.U (J.S e) (J.p e) (J.q e) :=
  Classical.choice (A.wall_banks (J.wall e) (remainder_around J.wall J.dis e))

def edge (w : W) : A.ArcBank (H.side w) J.U :=
  Classical.choice (A.arc_bank _ fun z hz =>
    remainder_side J.wall ((H.side w).disjoint z hz)
      (fun e he => H.unmarked w z hz (he.symm ▸ (J.p e).property))
      (fun e he => H.unmarked w z hz (he.symm ▸ (J.q e).property)))

def sep (e : E) : Separation A (J.S e) (J.p e) (J.q e) H.start H.stop H.mid :=
  Classical.choice (H.separate _ _ _ (J.wall e))

def point (C : Region J.U) : D := C.nonempty.choose

theorem pt (C : Region J.U) : J.point C ∈ C.pts := C.nonempty.choose_spec

def value (e : E) (C : Region J.U) : ℤ := (J.sep e).value (J.point C)

theorem off (e : E) {x : D} (h : x ∈ J.U) : x ∉ J.S e :=
  fun hx => h.2 (Set.mem_iUnion.mpr ⟨e,hx⟩)

theorem at_point (e : E) (C : Region J.U) {x : D} (hx : x ∈ C.pts) :
    J.value e C = (J.sep e).value x := by
  apply eq_on_preconnected C.pre _ _ (J.pt C) hx
  intro z hz
  obtain ⟨r, hr, h⟩ := (J.sep e).stable z (J.hi (C.subset hz)) (J.off e (C.subset hz))
  exact ⟨r,hr,fun w hw hw' => h w hw (J.hi (C.subset hw')) (J.off e (C.subset hw'))⟩

theorem one (e : E) :
    J.value e (J.bank e).left - J.value e (J.bank e).right = 1 := by
  obtain ⟨o,ho,h⟩ := (J.bank e).mid
  obtain ⟨r,hr,hr'⟩ := (J.sep e).crossing o ho
  obtain ⟨w,hw,z,hz,h₁,h₂,h₃,h₄⟩ := h r hr
  rw [J.at_point e _ hw,J.at_point e _ hz]
  exact hr' w z h₁ h₂ (J.hi ((J.bank e).left.subset hw))
    (J.hi ((J.bank e).right.subset hz)) h₃ h₄

theorem other (e d : E) (hne : d ≠ e) :
    J.value e (J.bank d).left = J.value e (J.bank d).right := by
  obtain ⟨o,ho,h⟩ := (J.bank d).mid
  obtain ⟨r,hr,hr'⟩ := (J.sep e).stable o (A.wall_inside (J.wall d) ho)
    (Set.disjoint_left.mp (J.dis hne) ho)
  obtain ⟨w,hw,z,hz,h₁,h₂,_⟩ := h r hr
  rw [J.at_point e _ hw,J.at_point e _ hz]
  have hw' := (J.bank d).left.subset hw
  have hz' := (J.bank d).right.subset hz
  exact (hr' w h₁ (J.hi hw') (J.off e hw')).trans (hr' z h₂ (J.hi hz') (J.off e hz')).symm

theorem boundary (e : E) (χ : ↥M → ℤ) :
    ∑ w, (χ (H.start w)-χ (H.stop w)) * J.value e (J.edge w).cell =
      χ (J.q e) - χ (J.p e) := by
  have hv (w : W) : J.value e (J.edge w).cell = (J.sep e).trace w := by
    obtain ⟨r,hr,h⟩ := (J.sep e).near w
    obtain ⟨x,hx,hx',_⟩ := (J.edge w).approach _ (H.onSide w) r hr
    exact (J.at_point e _ hx).trans (h x hx' (J.hi ((J.edge w).cell.subset hx)))
  simp_rw [hv]
  exact (J.sep e).balance χ

def system : CutSystem (Region J.U) (↥M) E W R.n where
  orig := rim.original
  src := J.p
  dst := J.q
  left := fun e => (J.bank e).left
  right := fun e => (J.bank e).right
  start := H.start
  stop := H.stop
  face := fun w => (J.edge w).cell
  gap := H.label
  bound := H.bounded
  total := H.total
  side := H.side_sum
  connected := by
    apply A.region_chain J.ho J.hi H.connected
    intro x hx hn
    have hu : x ∈ ⋃ e, J.S e := by
      by_contra h
      exact hn ⟨hx,h⟩
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hu
    exact ⟨e,(J.bank e).lc he,(J.bank e).rc he,(J.bank e).join he⟩
  sep := J.value
  one := J.one
  other := J.other
  boundary := J.boundary

theorem anchor_exists (w : W) :
    ∃ x ∈ (J.edge w).cell.pts, B.gap (H.label w) x ∧ (∀ j, B.gap j x → j = H.label w) ∧
      A.LeftAt (H.start w) (H.stop w) x := by
  obtain ⟨r,hr,h⟩ := H.only w
  obtain ⟨x,hx,hx',hl⟩ := (J.edge w).approach _ (H.onSide w) r hr
  obtain ⟨i,hi⟩ := B.cover x
  exact ⟨x,hx,(h x hx' i hi) ▸ hi,h x hx',hl⟩

end Arrangement
end GilbertPollak.Plane
end
end

/-! ## Dissect -/
section
/-! Cut a physical surface simultaneously along any finite compatible
family, including the empty family. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Atlas
open scoped Classical

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {B : Banks R A}
  {W E : Type} [Fintype W] [Fintype E] {M : Finset D} {rim : Rim B M}

namespace Arrangement
variable {H : Outline rim W} (J : Arrangement H E)

def cells : Region J.U ⊕ W → Set D := Sum.elim Region.pts (fun _ => ∅)

def anchors : Region J.U ⊕ W → D :=
  Sum.elim J.point fun w => (J.anchor_exists w).choose

theorem anchors_mem (w : W) : J.anchors (.inr w) ∈ (J.edge w).cell.pts :=
  (J.anchor_exists w).choose_spec.1

theorem join_side (w : W) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = J.point (J.edge w).cell ∧
      c 1 = J.anchors (.inr w) ∧ ∀ t, A.inside (c t) ∧
        c t ∈ interior (closure (J.edge w).cell.pts ∪ closure (∅ : Set D)) := by
  let C := (J.edge w).cell
  obtain ⟨c,hc,h₀,h₁,h⟩ :=
    A.region_path J.ho J.hi C (J.pt C) (J.anchors_mem w)
  refine ⟨c,hc,h₀,h₁,fun t => ⟨J.hi (C.subset (h t)),?_⟩⟩
  apply interior_maximal _ (A.region_open J.ho J.hi C) (h t)
  exact fun _ hx => Or.inl (subset_closure hx)

theorem join_wall (e : E) :
    ∃ c : ℝ → D, Continuous c ∧ c 0 = J.point (J.bank e).left ∧
      c 1 = J.point (J.bank e).right ∧ ∀ t, A.inside (c t) ∧
        c t ∈ interior (closure (J.bank e).left.pts ∪ closure (J.bank e).right.pts) := by
  obtain ⟨o,ho,_⟩ := (J.bank e).mid
  exact A.region_bridge J.ho J.hi _ _ ((J.bank e).lc ho) ((J.bank e).rc ho)
    (A.wall_inside (J.wall e) ho) ((J.bank e).join ho) (J.pt _) (J.pt _)

def cut : Cut rim (⋃ e, J.S e) (Region J.U ⊕ W) (E ⊕ W) where
  G := J.system.network (fun x => A.dev x)
  marks := rfl
  length := fun _ _ => rfl
  inc := by
    let : Nonempty (Region J.U) := ⟨(J.edge (Classical.choice H.existsSide)).cell⟩
    exact J.system.incidence _
  tree := J.system.tree _
  cell := J.cells
  op := by
    rintro (C|w)
    · exact A.region_open J.ho J.hi C
    · exact isOpen_empty
  connected := by
    rintro (C|w)
    · exact C.pre
    · exact isPreconnected_empty
  inward := by
    rintro (C|w) x hx
    · exact J.hi (C.subset hx)
    · exact False.elim hx
  avoids := by
    rintro (C|w) x hx
    · exact (C.subset hx).2
    · exact False.elim hx
  anchor := J.anchors
  inside := by
    rintro (C|w)
    · exact J.hi (C.subset (J.pt C))
    · exact J.hi ((J.edge w).cell.subset (J.anchors_mem w))
  inner := by
    rintro (C|w) h
    · exact J.pt C
    · exact False.elim (h ⟨H.label w,rfl⟩)
  outer := by
    rintro (C|w) i h
    · exact False.elim h
    · change H.label w = i at h
      subst i
      exact ⟨(J.anchor_exists w).choose_spec.2.1,rfl,(J.anchor_exists w).choose_spec.2.2.1⟩
  path := by
    rintro f g ⟨e,_,rfl,rfl⟩
    cases e with
    | inl e => exact J.join_wall e
    | inr w => exact J.join_side w
  edges := by
    rintro (e|w) _
    · obtain ⟨o,ho,hm⟩ := (J.bank e).mid
      exact ⟨(J.bank e).lp,(J.bank e).lq,Or.inl ⟨(J.bank e).rp,(J.bank e).rq,
        o,(J.bank e).rc ho,A.wall_inside (J.wall e) ho,hm⟩⟩
    · exact ⟨(J.edge w).src,(J.edge w).dst,Or.inr ⟨H.label w,rfl,H.first w,H.last w,
        J.anchors (.inr w),J.anchors_mem w,(J.anchor_exists w).choose_spec.2.1,
        (J.anchor_exists w).choose_spec.2.2.2⟩⟩

end Arrangement

theorem Outline.cutting (H : Outline rim W) : rim.Cutting := by
  intro F hF hs hd
  let : Fintype ↥F := hF.fintype
  have hex (e : ↥F) : ∃ p q : ↥M, A.Wall e.val p q := by
    obtain ⟨x,v,hv,L,hp,hq,he⟩ := hs e.property
    exact ⟨⟨_,hp⟩,⟨_,hq⟩,x,v,hv,L,rfl,rfl,he⟩
  choose p q hw using hex
  let J : Arrangement H (↥F) :=
    ⟨Subtype.val,p,q,hw,fun i j h => hd i.property j.property (fun e => h (Subtype.ext e))⟩
  have he : ⋃₀ F = ⋃ e, J.S e := by
    ext x
    simp [J,Set.mem_sUnion,Set.mem_iUnion]
  rw [he]
  exact ⟨_,_,⟨J.cut⟩⟩

end GilbertPollak.Plane
end
end

/-! ## SideData -/
section
/-!
Straight side data for the initial height.

Finite closedness of the bank cover makes a unique gap persist in a
neighborhood. A boundary chart may be restricted to that neighborhood,
where the affine formula of the gap gives the boundary trace.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Metric Filter
open scoped Topology

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D} {M : Finset D}

/-- Every gap containing a sufficiently close point also contains x.
In particular, at a uniquely covered point the same gap is unique nearby. -/
theorem Banks.local_gap (B : Banks R A) {x : D} {i : ℕ}
    (h : ∀ j, B.gap j x → j = i) :
    ∃ r > 0, ∀ z ∈ ball x r, B.gap i z ∧ ∀ j, B.gap j z → j = i := by
  have near : ∀ᶠ z in 𝓝 x, ∀ j ∈ Finset.range (R.n + 1), B.gap j z → B.gap j x := by
    rw [Filter.eventually_all_finset]
    intro j _
    by_cases hj : B.gap j x
    · exact Eventually.of_forall fun _ _ => hj
    · have hnot : ∀ᶠ z in 𝓝 x, ¬ B.gap j z := (B.closed j).isOpen_compl.mem_nhds hj
      exact hnot.mono fun _ hz hgap => (hz hgap).elim
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff_ball.mp near
  refine ⟨r, hr, ?_⟩
  intro z hz
  have uniq (j : ℕ) (hj : B.gap j z) : j = i :=
    h j (hnear z hz j (Finset.mem_range.mpr (Nat.lt_succ_of_le (B.finite j z hj))) hj)
  obtain ⟨j, hj⟩ := B.cover z
  exact ⟨uniq j hj ▸ hj, uniq⟩

private def sideForm (u : ℂ) (x y : ℝ) : ℂ →L[ℝ] ℝ :=
  ((vec u x y).im / rho) • Complex.reCLM - ((vec u x y).re / rho) • Complex.imCLM

private theorem sideForm_apply (u : ℂ) (x y : ℝ) (z : ℂ) :
    sideForm u x y z = form u x y z := by
  change ((vec u x y).im / rho) * z.re - ((vec u x y).re / rho) * z.im = _
  unfold form wedge
  ring

/-- The gap formula supplies the required continuous linear functional,
including on the straight edge of the half-disk. -/
theorem Banks.side_data (B : Banks R A) (rim : Rim B M)
    (h : ∀ a, ¬ A.inside a → a ∉ M → ∃ (C : A.SideChart a) (i : ℕ),
      ∀ z ∈ Metric.ball a C.r, B.gap i z) : A.StraightSides B.old M := by
  refine ⟨B.old_continuous, rim.onBoundary, ?_⟩
  intro x hx hm
  obtain ⟨C, i, hi⟩ := h x hx hm
  obtain ⟨c, hc⟩ := B.old_affine i
  refine ⟨C, sideForm R.u (R.X i) (R.Y i), ?_⟩
  intro z hz _
  have hmem : C.lift z ∈ ball x C.r := by
    rw [← C.image]
    exact ⟨z, hz, rfl⟩
  rw [hc _ (hi _ hmem), hc _ (hi _ (mem_ball_self C.pos)),
      C.dev z hz, form_add, sideForm_apply]
  ring

/-- Restriction to a smaller radius preserves the centered half-disk
coordinates because the lift is isometric and sends zero to x. -/
theorem Atlas.SideChart.shrink_to {x : D} (C : A.SideChart x) {s : ℝ} (hs : 0 < s) :
    ∃ C' : A.SideChart x, C'.r ≤ s := by
  let r := min C.r s
  have hr : r ≤ C.r := min_le_left _ _
  have sub : Atlas.halfDisk C.N r ⊆ Atlas.halfDisk C.N C.r :=
    fun _ hz => ⟨ball_subset_ball hr hz.1, hz.2⟩
  have hz : (0 : ℂ) ∈ Atlas.halfDisk C.N C.r := ⟨mem_ball_self C.pos, by simp⟩
  have length (z : ℂ) (h : z ∈ Atlas.halfDisk C.N C.r) :
      dist (C.lift z) x = dist z 0 := by
    simpa only [C.center] using C.iso z h 0 hz
  have image : C.lift '' Atlas.halfDisk C.N r = ball x r := by
    ext y
    constructor
    · rintro ⟨z, h, rfl⟩
      rw [mem_ball, length z (sub h)]
      exact h.1
    · intro hy
      have h := ball_subset_ball hr hy
      rw [← C.image] at h
      obtain ⟨z, h, rfl⟩ := h
      rw [mem_ball, length z h] at hy
      exact ⟨z, ⟨hy, h.2⟩, rfl⟩
  exact ⟨⟨r, lt_min C.pos hs, C.N, C.nonzero, C.lift,
    fun z h w hw => C.iso z (sub h) w (sub hw),
    fun z h => C.dev z (sub h), fun z h => C.inside z (sub h), image⟩, min_le_right _ _⟩

/-- It suffices to have a chart and unique gap membership at the
unmarked boundary point itself. -/
theorem Banks.side_data_of_unique (B : Banks R A) (rim : Rim B M)
    (h : ∀ x, ¬ A.inside x → x ∉ M → Nonempty (A.SideChart x) ∧ ∃! i, B.gap i x) :
    A.StraightSides B.old M := by
  apply B.side_data rim
  intro x hx hm
  obtain ⟨⟨C⟩, i, _, hi⟩ := h x hx hm
  obtain ⟨s, hs, hgap⟩ := B.local_gap hi
  obtain ⟨C', hr⟩ := C.shrink_to hs
  exact ⟨C', i, fun z hz => (hgap z (ball_subset_ball hr hz)).1⟩

end GilbertPollak.Plane
end
end

/-! ## Radial -/
section
/-!
Boundary charts from finite families of Euclidean sectors.

Different sectors can represent the same developed rays on different
sheets. A point approaching the center only needs to belong to one
sector. Within it the normalized radial parameter is intrinsic distance,
and each developed point has at most one lift.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Atlas
open Set Metric
open scoped Topology

variable {D : Type*} [MetricSpace D]

/-- A closed cone of directions truncated by an open ball. Its lift
preserves distances on this piece, with the center at a. Interior and
boundary rays retain their status under positive rescaling. -/
structure Sector (A : Atlas D) (a : D) (r : ℝ) where
  K : Set ℂ
  closed : IsClosed K
  zero : 0 ∈ K
  scale : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → t • z ∈ K
  lift : ℂ → D
  center : lift 0 = a
  iso : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ w ∈ ball (0 : ℂ) r ∩ K,
    dist (lift z) (lift w) = dist z w
  dev : ∀ z ∈ ball (0 : ℂ) r ∩ K, A.dev (lift z) = A.dev a + z
  inside : ∀ z ∈ ball (0 : ℂ) r ∩ K, ∀ t : ℝ, 0 < t →
    t • z ∈ ball (0 : ℂ) r ∩ K → (A.inside (lift (t • z)) ↔ A.inside (lift z))

variable {A : Atlas D} {a : D} {r : ℝ}

namespace Sector

variable (S : A.Sector a r)

def pts : Set D := S.lift '' (ball (0 : ℂ) r ∩ S.K)

theorem injective_dev : InjOn A.dev S.pts := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [S.dev _ hz, S.dev _ hw] at he
  exact congrArg S.lift (add_left_cancel he)

theorem continuous : ContinuousOn S.lift (ball (0 : ℂ) r ∩ S.K) := by
  apply Metric.continuousOn_iff.mpr
  intro z hz ε hε
  refine ⟨ε, hε, ?_⟩
  intro w hw h
  rwa [S.iso w hw z hz]

/-- Extend the ray through an interior point to any smaller common
radius. This also covers the case when the given point lies on a ray
shared by two sectors. -/
theorem radial_segment (ha : ¬ A.inside a) {d : ℝ} (hd : d < r)
    {y : D} (hy : y ∈ S.pts) (hi : A.inside y) :
    ∃ (f : ℝ → D) (v : ℂ), f 0 = a ∧ f (dist y a) = y ∧
      ContinuousOn f (Icc 0 d) ∧ (∀ t ∈ Ioo 0 d, A.inside (f t)) ∧
      (∀ t ∈ Icc 0 d, A.dev (f t) = A.dev a + t • v) := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hz.1)
  have hdist : dist (S.lift z) a = ‖z‖ := by
    have he := S.iso z hz 0 ⟨mem_ball_self hr, S.zero⟩
    rwa [S.center, dist_zero_right] at he
  have hn : 0 < ‖z‖ := by
    rw [← hdist]
    exact dist_pos.mpr (fun he => ha (he ▸ hi))
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let p (t : ℝ) := t • v
  have hmem (t : ℝ) (ht : t ∈ Icc 0 d) : p t ∈ ball (0 : ℂ) r ∩ S.K := by
    refine ⟨?_, S.scale _ (S.scale _ hz.2 _ (inv_nonneg.mpr hn.le)) t ht.1⟩
    unfold p
    rw [mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hd
  have hp : Continuous p := continuous_id.smul continuous_const
  refine ⟨S.lift ∘ p, v, by simp [p, S.center], ?_,
    S.continuous.comp hp.continuousOn (fun t ht => hmem t ht), ?_,
    fun t ht => S.dev _ (hmem t ht)⟩
  · simp only [Function.comp_apply, p, v, hdist, smul_inv_smul₀ hn.ne']
  · intro t ht
    have hscale : (t * ‖z‖⁻¹) • z ∈ ball (0 : ℂ) r ∩ S.K := by
      rw [mul_smul]
      exact hmem _ (Ioo_subset_Icc_self ht)
    have h := (S.inside z hz _ (mul_pos ht.1 (inv_pos.mpr hn)) hscale).mpr hi
    rw [mul_smul] at h
    exact h

end Sector

/-- A common sector radius at this point. Only the union of the lifted
sectors needs to be a neighborhood, which may have a smaller radius. -/
def SectorCover (A : Atlas D) (a : D) : Prop :=
  ∃ r > 0, ∃ F : Set (A.Sector a r), F.Finite ∧ (⋃ S ∈ F, S.pts) ∈ 𝓝 a

/-- The two consequences of a finite sector cover needed for the
envelope and finiteness of the set of possible marked chords. -/
theorem radial_sectors (A : Atlas D) (M : Finset D) (hm : ∀ a ∈ M, ¬ A.inside a)
    (cover : ∀ a, ¬ A.inside a → A.SectorCover a) :
    A.Radial ∧ A.FiniteSectors M := by
  constructor
  · intro x hx
    obtain ⟨r, hr, F, _, hcov⟩ := cover x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    let d := min δ (r / 2)
    have hd : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨d, lt_min hδ (half_pos hr), ?_⟩
    intro y hi hy
    have hball : y ∈ ball x δ := hy.trans_le (min_le_left _ _)
    obtain ⟨S, _, hS⟩ := mem_iUnion₂.mp (hsub hball)
    exact S.radial_segment hx hd hS hi
  · apply A.finiteSectors_of_cover M
    intro x hx
    obtain ⟨r, _, F, hf, hcov⟩ := cover x (hm x hx)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hcov
    refine ⟨δ, hδ, Sector.pts '' F, hf.image _, ?_, ?_⟩
    · intro y hy
      obtain ⟨S, hF, hS⟩ := mem_iUnion₂.mp (hsub hy)
      exact ⟨S.pts, mem_image_of_mem _ hF, hS⟩
    · rintro _ ⟨S, _, rfl⟩
      exact S.injective_dev

/-- A straight side chart is a single sector, with its closed inward
half-plane as cone. -/
def SideChart.toSector (C : A.SideChart a) : A.Sector a C.r where
  K := {z | 0 ≤ C.N z}
  closed := isClosed_le continuous_const C.N.continuous
  zero := by simp
  scale := by
    intro z hz t ht
    change 0 ≤ C.N (t • z)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht hz
  lift := C.lift
  center := C.center
  iso := C.iso
  dev := C.dev
  inside := by
    intro z hz t ht ht'
    rw [C.inside _ ht', C.inside _ hz, map_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left ht]

theorem SideChart.sectorCover (C : A.SideChart a) : A.SectorCover a := by
  refine ⟨C.r, C.pos, {C.toSector}, finite_singleton _, ?_⟩
  have he : C.toSector.pts = ball a C.r := C.image
  simpa only [biUnion_singleton, he] using ball_mem_nhds a C.pos

/-- With straight sides already supplied, it suffices to check finite
sector covers only at the marks. -/
theorem StraightSides.radial_sectors {g : D → ℝ} {M : Finset D}
    (sides : A.StraightSides g M) (marks : ∀ x ∈ M, A.SectorCover x) :
    A.Radial ∧ A.FiniteSectors M := by
  apply A.radial_sectors M sides.marks
  intro x hx
  by_cases hm : x ∈ M
  · exact marks x hm
  obtain ⟨C, _, _⟩ := sides.side x hx hm
  exact C.sectorCover

end GilbertPollak.Plane.Atlas
end
end

/-! ## Perimeter -/
section
/-!
Physical boundary data with no cutting assumptions. A small link at a
corner runs from the outgoing to the incoming side. Both maps from sides
to endpoints are bijections on marks, even when the development repeats.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Atlas Finset Metric
open scoped Classical Topology
variable {W : Type} [Fintype W] {D : Type} [MetricSpace D] {A : Atlas D}
  {a b : ℂ} {P : Finset ℂ} {l : ℝ} {R : Reciprocal a b P l}
  {M : Finset D} {B : Banks R A} {rim : Rim B M}

/-- The interior charts already provide local path connectivity. -/
theorem Atlas.locally_paths (A : Atlas D) : LocallyPathConnectedSpace {x | A.inside x} := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro T hT
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hT
  let C := (A.devChart x x.property).some
  let r := min d C.r
  have hr : 0 < r ∧ r ≤ C.r := ⟨lt_min hd C.pos,min_le_right _ _⟩
  refine ⟨ball x r,ball_mem_nhds x hr.1,?_,(ball_subset_ball (min_le_left _ _)).trans h⟩
  ·
    have hu : ball x.val r ⊆ ball x.val C.r := ball_subset_ball hr.2
    have sub : ball (A.dev x) r ⊆ ball (A.dev x) C.r := ball_subset_ball hr.2
    have him : ball x.val r = C.lift '' (ball (A.dev x) r) := by
      ext z
      constructor
      · intro hz
        exact ⟨A.dev z, by rw [mem_ball, C.iso _ (hu hz) _ (mem_ball_self C.pos)]; exact hz,
          C.lift_dev (hu hz)⟩
      rintro ⟨y,hy,rfl⟩
      rw [mem_ball,← C.iso _ (C.lift_mem _ (sub hy)) _ (mem_ball_self C.pos), C.dev_lift _ (sub hy)]
      exact hy
    have hp : IsPathConnected (ball x.val r) := by
      rw [him]
      exact ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr.1⟩).image'
        (C.continuous.mono sub)
    exact hp.preimage_coe fun z hz => C.inside _ (hu hz)


structure Perimeter (rim : Rim B M) (W : Type) [Fintype W] where
  start : W ≃ ↥M
  stop : W ≃ ↥M
  side : ∀ w, A.Arc (start w) (stop w)
  unmarked : ∀ w z, z ∈ (side w).side → z ∉ M
  cover : ∀ z, ¬ A.inside z → z ∉ M → ∃ w, z ∈ (side w).side
  label : W → ℕ
  unique : ∀ w z, z ∈ (side w).side → ∀ i, B.gap i z → i = label w
  walk : ∀ i ≤ R.n, Walk start stop (rim.original i) (rim.original (Network.nextMark R.n i))
    (univ.filter fun w => i = label w)
  corners : ∀ m : ↥M, A.Corner m (side (start.symm m)).side (side (stop.symm m)).side

namespace Perimeter
variable (H : Perimeter rim W)

theorem gap (w : W) {z : D} (hz : z ∈ (H.side w).side) : B.gap (H.label w) z := by
  obtain ⟨i,hi⟩ := B.cover z
  exact (H.unique w z hz i hi) ▸ hi

theorem ends (w : W) : B.gap (H.label w) (H.start w) ∧ B.gap (H.label w) (H.stop w) := by
  have sub : closure (H.side w).side ⊆ {z | B.gap (H.label w) z} :=
    closure_minimal (fun _ hz => H.gap w hz) (B.closed _)
  exact ⟨sub (H.side w).ends.1,sub (H.side w).ends.2⟩

include H in
theorem sides : A.StraightSides B.old M := by
  apply B.side_data_of_unique rim
  intro z hz h
  obtain ⟨w,hw⟩ := H.cover z hz h
  obtain ⟨_,_,⟨C,_⟩,_⟩ := (H.side w).collar z hw
  exact ⟨⟨C⟩,H.label w,H.gap w hw,H.unique w z hw⟩

def ofLift (H : Perimeter rim W) (hc : IsPreconnected {x | A.inside x})
    (hl : CircleLift {x | A.inside x}) :
    Outline rim W where
  connected := hc
  existsSide := ⟨H.start.symm (rim.original 0)⟩
  start := H.start
  stop := H.stop
  side := H.side
  mid := fun w => (H.side w).connected.nonempty.choose
  onSide := fun w => (H.side w).connected.nonempty.choose_spec
  unmarked := H.unmarked
  label := H.label
  bounded := fun w => B.finite _ _ (H.ends w).1
  first := fun w => (H.ends w).1
  last := fun w => (H.ends w).2
  only := by
    intro w
    obtain ⟨r, hr, h⟩ := B.local_gap (H.unique w _ (H.side w).connected.nonempty.choose_spec)
    exact ⟨r,hr,fun x hx => (h x hx).2⟩
  walk := H.walk
  separate := by
    intro S p q wall
    obtain ⟨J⟩ := A.jump_of_lift hl wall
    exact separation_of_jump wall J _ _ H.side _
      (fun w => (H.side w).connected.nonempty.choose_spec) H.unmarked rim.onBoundary H.corners

def outline (H : Perimeter rim W) [SimplyConnectedSpace {x | A.inside x}] :
    Outline rim W := by
  let _ := A.locally_paths
  exact H.ofLift (isPreconnected_iff_preconnectedSpace.mpr inferInstance) circle_lift

include H in
theorem cutting [SimplyConnectedSpace {x | A.inside x}] : rim.Cutting :=
  H.outline.cutting

end Perimeter
end GilbertPollak.Plane
end
end

/-! ## Tiles -/
section
/-!
A finite cover by compact convex tiles gives the one-sided gap intervals
needed for line sweeps. On each tile the inverse of development is
continuous. Uniqueness of interior lifts forces the straight trace
between any two interior visits to that tile to remain in it. At a
boundary point only closure and continuity are used.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Set Metric

variable {D : Type} [MetricSpace D] {A : Atlas D}
  {a b : ℂ} {P : Finset ℂ} {l : ℝ} {R : Reciprocal a b P l}

/-- Tiles may overlap. Each develops injectively to a convex subset of
the plane and belongs to one of the original closed gaps. -/
def Banks.Tiled (B : Banks R A) : Prop :=
  ∃ F : Set (Set D), F.Finite ∧ (∀ x, ∃ T ∈ F, x ∈ T) ∧
    ∀ T ∈ F, IsCompact T ∧ Set.InjOn A.dev T ∧ Convex ℝ (A.dev '' T) ∧
      ∃ i, ∀ x ∈ T, B.gap i x

namespace Banks.Tiled
variable {B : Banks R A} {x : D} {v : ℂ} {T : Set D}

theorem compactSpace (h : B.Tiled) : CompactSpace D := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  have he : ⋃₀ F = univ := eq_univ_of_forall (fun z => cover z)
  have hc := hf.isCompact_sUnion (fun U hU => (tiles U hU).1)
  rw [he] at hc
  exact ⟨hc⟩

theorem finiteSectors (h : B.Tiled) (M : Finset D) : A.FiniteSectors M := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  apply A.finiteSectors_of_cover M
  intro y _
  exact ⟨1, zero_lt_one, F, hf, fun z _ => cover z, fun U hU => (tiles U hU).2.1⟩

/-- On the developed image of a compact injective tile the preimage
of a closed set under the inverse is the image of a compact subset. -/
private theorem inverse_continuous [Nonempty D]
    (hc : IsCompact T) (hi : InjOn A.dev T) :
    ContinuousOn (Function.invFunOn A.dev T) (A.dev '' T) := by
  apply continuousOn_iff_isClosed.mpr
  intro U hU
  refine ⟨A.dev '' (T ∩ U), ((hc.inter_right hU).image A.continuous).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem hz, h⟩, Function.invFunOn_eq hz⟩, hz⟩
  · rintro ⟨⟨w, ⟨hw, hw'⟩, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hw]

private theorem line_continuous (L : A.Line x v) :
    ContinuousOn L.move (Icc L.lo L.hi) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε, hε, ?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst
  exact (L.length s hs t ht).trans_lt hst

/-- The straightened segment between two visits lies in the developed
tile by convexity. This step only concerns the image in the plane. -/
private theorem image_segment (L : A.Line x v) (cv : Convex ℝ (A.dev '' T))
    {s t : ℝ} (hs : s ∈ Icc L.lo L.hi) (ht : t ∈ Icc L.lo L.hi)
    (hsT : L.move s ∈ T) (htT : L.move t ∈ T) :
    MapsTo (A.dev ∘ L.move) (Icc s t) (A.dev '' T) := by
  intro u hu
  obtain ⟨c, d, hc, hd, hcd, h⟩ := Icc_subset_segment hu
  have hmem := cv (mem_image_of_mem A.dev hsT) (mem_image_of_mem A.dev htT) hc hd hcd
  rw [L.straight _ hs, L.straight _ ht, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hcd, one_smul, smul_smul, smul_smul, ← add_smul] at hmem
  rw [smul_eq_mul, smul_eq_mul] at h
  change A.dev (L.move u) ∈ A.dev '' T
  rw [L.straight _ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩]
  rwa [h] at hmem

/-- Along an open straight trace, the parameters in one tile form an
interval. The first lift stays inside the disk, so uniqueness applies
even if the lift through the inverse tile could meet its boundary. -/
private theorem tile_interval (L : A.Line x v) (hc : IsCompact T)
    (hi : InjOn A.dev T) (cv : Convex ℝ (A.dev '' T))
    {m n : ℝ} (hm : L.lo ≤ m) (hn : n ≤ L.hi) :
    OrdConnected (Ioo m n ∩ L.move ⁻¹' T) := by
  let _ : Nonempty D := ⟨x⟩
  rw [ordConnected_iff]
  intro s hs t ht hst
  have sub : Icc s t ⊆ Ioo m n :=
    fun _ hu => ⟨hs.1.1.trans_le hu.1, hu.2.trans_lt ht.1.2⟩
  have inside (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Ioo L.lo L.hi :=
    ⟨hm.trans_lt (sub hu).1, (sub hu).2.trans_le hn⟩
  have sub' : Icc s t ⊆ Icc L.lo L.hi := fun u hu => Ioo_subset_Icc_self (inside u hu)
  have hs' : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht' : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have maps := image_segment L cv (sub' hs') (sub' ht') hs.2 ht.2
  let q := Function.invFunOn A.dev T ∘ (A.dev ∘ L.move)
  have cp := (line_continuous L).mono sub'
  have cq : ContinuousOn q (Icc s t) :=
    (inverse_continuous hc hi).comp (A.continuous.comp_continuousOn cp) maps
  have he : EqOn L.move q (Icc s t) := by
    refine A.lifts_eqOn isPreconnected_Icc cp cq ?_ ?_ hs' ?_
    · intro u hu
      exact L.interior _ (inside u hu).1 (inside u hu).2
    · intro u hu
      exact (Function.invFunOn_eq (maps hu)).symm
    · exact (hi.leftInvOn_invFunOn hs.2).symm
  intro u hu
  refine ⟨sub hu, ?_⟩
  change L.move u ∈ T
  rw [he hu]
  exact Function.invFunOn_mem (maps hu)

/-- On a nonempty open subinterval, every point of its closure is
approached through a single tile. Its parameter interval is connected,
as is the closure of that interval. Both ends are therefore included. -/
private theorem interval_to (h : B.Tiled) (L : A.Line x v) {m n t : ℝ}
    (hm : L.lo ≤ m) (hn : n ≤ L.hi) (hmn : m < n) (ht : t ∈ Icc m n) :
    ∃ s ∈ Ioo m n, ∃ i, ∀ u ∈ Icc s t ∪ Icc t s, B.gap i (L.move u) := by
  obtain ⟨F, hf, cover, tiles⟩ := h
  let trace (U : Set D) := Ioo m n ∩ L.move ⁻¹' U
  have hsub : Ioo m n ⊆ ⋃ U ∈ F, trace U := by
    intro u hu
    obtain ⟨U, hU, hmem⟩ := cover (L.move u)
    exact mem_iUnion₂.mpr ⟨U, hU, hu, hmem⟩
  have ht' : t ∈ closure (Ioo m n) := by rwa [closure_Ioo hmn.ne]
  have near := closure_mono hsub ht'
  rw [hf.closure_biUnion trace] at near
  obtain ⟨U, hU, htu⟩ := mem_iUnion₂.mp near
  obtain ⟨hc, hi, cv, i, gap⟩ := tiles U hU
  obtain ⟨s, hs⟩ := closure_nonempty_iff.mp (show (closure (trace U)).Nonempty from ⟨t, htu⟩)
  have interval : OrdConnected (closure (trace U)) :=
    isPreconnected_iff_ordConnected.mp (tile_interval L hc hi cv hm hn).isPreconnected.closure
  have keep : closure (trace U) ⊆ Icc L.lo L.hi ∩ L.move ⁻¹' U := by
    refine closure_minimal ?_
      ((line_continuous L).preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed)
    exact fun _ hu => ⟨⟨hm.trans hu.1.1.le, hu.1.2.le.trans hn⟩, hu.2⟩
  refine ⟨s, hs.1, i, ?_⟩
  intro u hu
  have hu' : u ∈ closure (trace U) := by
    rcases hu with hu | hu
    · exact interval.out (subset_closure hs) htu hu
    · exact interval.out htu (subset_closure hs) hu
  exact gap _ (keep hu').2

/-- Take a short sector on each side of the parameter. At an endpoint
only the value at that endpoint is required on the missing side. -/
theorem sectors (h : B.Tiled) : B.Sectors := by
  intro x _ v _ L t hlo hhi
  have left : ∃ d > 0, ∃ i, ∀ u, L.lo ≤ u → t-d < u → u ≤ t → B.gap i (L.move u) := by
    rcases hlo.eq_or_lt with he | ht
    · obtain ⟨i, hi⟩ := B.cover (L.move t)
      refine ⟨1, zero_lt_one, i, ?_⟩
      intro u hu _ hut
      rwa [show u = t by linarith]
    · obtain ⟨s, hs, i, seg⟩ := interval_to h L le_rfl hhi ht (show t ∈ Icc L.lo t from ⟨hlo, le_rfl⟩)
      refine ⟨t-s, sub_pos.mpr hs.2, i, ?_⟩
      intro u _ hu hut
      exact seg u (Or.inl ⟨by linarith, hut⟩)
  have right : ∃ d > 0, ∃ j, ∀ u, u ≤ L.hi → t ≤ u → u < t+d → B.gap j (L.move u) := by
    rcases hhi.eq_or_lt with he | ht
    · obtain ⟨j, hj⟩ := B.cover (L.move t)
      refine ⟨1, zero_lt_one, j, ?_⟩
      intro u hu htu _
      rwa [show u = t by linarith]
    · obtain ⟨s, hs, j, seg⟩ := interval_to h L hlo le_rfl ht (show t ∈ Icc t L.hi from ⟨le_rfl, hhi⟩)
      refine ⟨s-t, sub_pos.mpr hs.1, j, ?_⟩
      intro u _ htu hu
      exact seg u (Or.inr ⟨htu, by linarith⟩)
  obtain ⟨d, hd, i, hL⟩ := left
  obtain ⟨e, he, j, hR⟩ := right
  refine ⟨min d e, lt_min hd he, i, j, ?_, ?_⟩
  · intro u hu hs ht
    exact hL u hu (by linarith [min_le_left d e]) ht
  · intro u hu ht hs
    exact hR u hu ht (by linarith [min_le_right d e])

end Banks.Tiled
end GilbertPollak.Plane
end
end

/-! ## Surface -/
section
/-!
Physical surface data for a finite polygonal construction.
All cutting properties, all analytic facts about the envelope, and the
line-sector condition are consequences of these data.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {D : Type} [MetricSpace D]
  {R : Reciprocal a b P l} {A : Atlas D}

structure Surface (R : Reciprocal a b P l) (A : Atlas D) where
  banks : Banks R A
  tiles : banks.Tiled
  marks : Finset D
  rim : Rim banks marks
  perimeter : Perimeter rim (↥marks)
  corners : ∀ z ∈ marks, A.SectorCover z
  simple : SimplyConnectedSpace {x | A.inside x}

namespace Surface
variable (H : Surface R A)

def cap (H : Surface R A) : Capped R A := by
  let _ := H.simple
  have side := H.perimeter.sides
  have radial := (side.radial_sectors H.corners).1
  exact ⟨H.banks,H.marks,H.rim,H.tiles.sectors,radial,H.tiles.finiteSectors _,
    side,H.perimeter.cutting⟩

include H in
theorem hasCap : HasCap R :=
  ⟨D,_,H.tiles.compactSpace,A,⟨H.cap⟩⟩

include H in
theorem bound : Real.sqrt 3 / 2 * mst (insert a P) ≤ l :=
  bound_of_cap R H.hasCap

end Surface

def HasSurface (R : Reciprocal a b P l) : Prop :=
  ∃ (D : Type) (_ : MetricSpace D) (A : Atlas D), Nonempty (Surface R A)

theorem HasSurface.hasCap (h : HasSurface R) : HasCap R := by
  obtain ⟨_,_,_,⟨H⟩⟩ := h
  exact H.hasCap

def SurfaceLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l),
    a ∉ P → 3 < (insert a P).card → R.EmbeddedTree → HasSurface R

theorem gilbert_pollak_of_surfaces (h : SurfaceLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_embedded (fun a b P l R ha ht he => (h a b P l R ha ht he).hasCap)

end GilbertPollak.Plane
end
end

/-! ## Obstacle -/
section
/-! Local planar data used to fill a gap by successive triangles. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
namespace Gap
open Metric Set
open scoped Topology

def area (a b x : ℂ) : ℝ := wedge (b-a) (x-a)
def InAngle (a b c x : ℂ) : Prop := 0 < area a b x ∧ 0 < area b c x
def Clear (S : Set ℂ) (a b : ℂ) : Prop :=
  ∀ x ∈ openSegment ℝ a b, ∀ᶠ y in 𝓝 x, y ∈ S → area a b y = 0

def Vacant (S : Set ℂ) (a b c : ℂ) : Prop :=
  ∀ᶠ x in 𝓝 b, x ∈ S → ¬ InAngle a b c x

/-- At a nonterminal local maximum on the tree, the tree is locally
contained in the level line. At a trivalent vertex no such maximum exists. -/
def MaxLaw (S : Set ℂ) (P : Finset ℂ) : Prop :=
  ∀ a b : ℂ, a ≠ b → ∀ x ∈ S, x ∉ P →
    (∀ᶠ y in 𝓝 x, y ∈ S → area a b y ≤ area a b x) →
    ∀ᶠ y in 𝓝 x, y ∈ S → area a b y = area a b x

/-- A nonterminal at which equality persists along a straight piece
has other points of that piece on both sides. -/
def PeakLaw (S : Set ℂ) (P : Finset ℂ) : Prop :=
  ∀ a b : ℂ, a ≠ b → ∀ x ∈ S, x ∉ P →
    (∀ᶠ y in 𝓝 x, y ∈ S → area a b y ≤ area a b x) →
    ∀ᶠ y in 𝓝 x, area a b y = area a b x → y ∈ S

structure Corner (S : Set ℂ) (a b c : ℂ) : Prop where
  turn : 0 < area a b c
  ab : Clear S a b
  bc : Clear S b c
  empty : Vacant S a b c

theorem area_continuous (a b : ℂ) : Continuous (area a b) := by
  unfold area wedge
  exact (continuous_const.mul (Complex.continuous_im.comp
    (continuous_id.sub continuous_const))).sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)))

theorem cycle (a b c : ℂ) : area a b c = area b c a := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

theorem reverse (a b c : ℂ) : area a b c = -area b a c := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

theorem split (a b c x : ℂ) : area a b x + area b c x + area c a x = area a b c := by
  simp only [area,wedge,Complex.sub_re,Complex.sub_im]
  ring

end Gap
end GilbertPollak.Plane
end
end

/-! ## BankTrail -/
section
/-! A bank of an embedded tree, traversed with the gap on the left.
Each turn at a junction is strictly positive. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set
variable {a b c d t : ℂ} {S : Set ℂ} {P : Finset ℂ} {L : List ℂ}

structure Step (S : Set ℂ) (P : Finset ℂ) (a b : ℂ) : Prop where
  ne : a ≠ b
  sub : segment ℝ a b ⊆ S
  clean : Clear S a b
  free : ∀ x ∈ openSegment ℝ a b, x ∉ P

inductive Trail (S : Set ℂ) (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → Prop
  | last {a b : ℂ} (edge : Step S P a b) : Trail S P a b [] b
  | step {a b c t : ℂ} {L : List ℂ} (edge : Step S P a b) (corner : Corner S a b c)
      (rest : Trail S P b c L t) : Trail S P a b (c::L) t

theorem Trail.first (h : Trail S P a b L t) : Step S P a b := by
  cases h with
  | last edge => exact edge
  | step edge => exact edge

/-- An unambiguous record of a gap chain including its two ends. -/
def Chain (S : Set ℂ) (P : Finset ℂ) (a t : ℂ) (path : List ℂ) : Prop :=
  ∃ b L, path = a :: b :: L ∧ Trail S P a b L t

end GilbertPollak.Plane.Gap
end
end

/-! ## Routes -/
section
/-! Local order in a contour traversal. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

def Route (S : Set ℂ) (P : Finset ℂ) (a t : ℂ) : Prop :=
  ∃ (b : ℂ) (L : List ℂ), Trail S P a b L t ∧
    ∀ x ∈ (b :: L).dropLast, x ∉ P

theorem Route.neighbors {S : Set ℂ} {P : Finset ℂ} {a t : ℂ} (h : Route S P a t) :
    ∃ b, Step S P a b := by
  obtain ⟨b, L, ht, _⟩ := h
  exact ⟨b,ht.first⟩

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstacleAdvance -/
section
/-!
Advancing past a vacant triangle. Points of the next edge sufficiently
close to its start remain on the positive side of the first edge.
The determinant identity then compares the two angles at that start.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap

open Metric Set

variable {S : Set ℂ} {a b c d : ℂ}

private theorem area_mix (a b c d : ℂ) (t : ℝ) :
    area a b ((1-t) • c + t • d) = (1-t) * area a b c + t * area a b d := by
  simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- If the outgoing edge crossed to the wrong side of ac, a small
positive step from c would lie in the open triangle abc. -/
private theorem nonnegative_turn (h : Corner S a b c) (k : Corner S b c d)
    (edge : segment ℝ c d ⊆ S)
    (blank : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) : 0 ≤ area a c d := by
  let y (t : ℝ) := (1-t) • c + t • d
  have hc : Continuous y := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have ho : IsOpen {t | 0 < area a b (y t)} :=
    isOpen_lt continuous_const ((area_continuous a b).comp hc)
  have h₀ : 0 < area a b (y 0) := by simpa [y] using h.turn
  obtain ⟨ε, hε, hnear⟩ := Metric.isOpen_iff.mp ho 0 h₀
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hy : y t ∈ S := edge ⟨1-t, t, sub_nonneg.mpr ht₁, ht.le, sub_add_cancel _ _, rfl⟩
  have hab : 0 < area a b (y t) := hnear (show t ∈ ball (0 : ℝ) ε by
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht])
  have hbc : 0 < area b c (y t) := by
    have hz : area b c c = 0 := by unfold area wedge; ring
    rw [show y t = (1-t) • c + t • d from rfl, area_mix, hz, mul_zero, zero_add]
    exact mul_pos ht k.turn
  have hca := blank (y t) hy ⟨hab, hbc⟩
  have hz : area c a c = 0 := by simp [area, wedge]
  rw [show y t = (1-t) • c + t • d from rfl, area_mix, hz, mul_zero, zero_add,
    reverse c a d, mul_neg, neg_nonpos] at hca
  exact nonneg_of_mul_nonneg_right hca ht

/-- Both summands on the right are strictly positive in the new angle. -/
private theorem area_product (a b c d x : ℂ) :
    area a c d * area b c x =
      area a b c * area c d x + area a c x * area b c d := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem angle_inclusion (h : Corner S a b c) (k : Corner S b c d)
    (ht : 0 < area a c d) {x : ℂ} (hx : InAngle a c d x) : InAngle b c d x := by
  have he := add_pos (mul_pos h.turn hx.2) (mul_pos hx.1 k.turn)
  rw [← area_product] at he
  exact ⟨pos_of_mul_pos_right he ht.le, hx.2⟩

/-- Replacing ab, bc by ac produces a new corner, except for a
straight continuation where the original strict turn at c is retained. -/
theorem advance (h : Corner S a b c) (k : Corner S b c d) (clean : Clear S a c)
    (edge : segment ℝ c d ⊆ S)
    (blank : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) :
    Corner S a c d ∨ (area a c d = 0 ∧ 0 < area b c d) := by
  rcases (nonnegative_turn h k edge blank).eq_or_lt with he | ht
  · exact Or.inr ⟨he.symm, k.turn⟩
  · left
    exact ⟨ht, clean, k.bc,
      k.empty.mono (fun _ hx hS ha => hx hS (angle_inclusion h k ht ha))⟩

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstaclePeak -/
section
/-!
Finding a terminal in an obstructed corner.

Maximize the height over the closing side, then maximize a second
linear coordinate on that level. Points entering the closure on the
two original side lines are excluded by the clearance and vacancy
conditions. At a nonterminal, the peak law would allow a further
step along the level line.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Metric Set
open scoped Topology

variable {S : Set ℂ} {P : Finset ℂ} {a b c x : ℂ}

private theorem area_coordinates (a b c x : ℂ) :
    area b c x • a + area c a x • b + area a b x • c =
      (area b c x + area c a x + area a b x) • x := by
  apply Complex.ext <;>
    simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem on_open_side (hz : area a b x = 0)
    (hl : 0 < area b c x) (hr : 0 < area c a x) : x ∈ openSegment ℝ a b := by
  have he := area_coordinates a b c x
  rw [hz, zero_smul, add_zero, add_zero] at he
  apply mem_openSegment_iff_div.mpr
  refine ⟨_, _, hl, hr, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, he,
    inv_smul_smul₀ (add_pos hl hr).ne']

/-- At positive height, passing to the closure of the part of S in
the angle introduces no point on either side line. -/
private theorem strict_angle (h : Corner S a b c)
    (hx : x ∈ closure {z ∈ S | InAngle a b c z}) (hp : 0 < area c a x) :
    InAngle a b c x := by
  have ha : 0 ≤ area a b x := by
    exact closure_minimal
      (show {z ∈ S | InAngle a b c z} ⊆ {z | 0 ≤ area a b z} from fun _ hz => hz.2.1.le)
      (isClosed_le continuous_const (area_continuous _ _)) hx
  have hb : 0 ≤ area b c x := by
    exact closure_minimal
      (show {z ∈ S | InAngle a b c z} ⊆ {z | 0 ≤ area b c z} from fun _ hz => hz.2.2.le)
      (isClosed_le continuous_const (area_continuous _ _)) hx
  have freq := mem_closure_iff_frequently.mp hx
  rcases ha.eq_or_lt with he | h₁
  · rcases hb.eq_or_lt with he' | h₂
    · have hcoord := area_coordinates a b c x
      rw [← he, ← he', zero_smul, zero_smul, zero_add, add_zero, zero_add, add_zero] at hcoord
      have hbx : b = x := smul_right_injective ℂ hp.ne' hcoord
      subst x
      exact (freq (h.empty.mono (fun _ hy hz => hy hz.1 hz.2))).elim
    · have clear := h.ab x (on_open_side he.symm h₂ hp)
      exact (freq (clear.mono (fun _ hy hz => hz.2.1.ne' (hy hz.1)))).elim
  · rcases hb.eq_or_lt with he | h₂
    · have clear := h.bc x (on_open_side he.symm hp h₁)
      exact (freq (clear.mono (fun _ hy hz => hz.2.2.ne' (hy hz.1)))).elim
    · exact ⟨h₁, h₂⟩

/-- A positive step parallel to the closing side preserves height and
strictly increases the coordinate measured from the first side. -/
private theorem level_step (hturn : 0 < area a b c)
    (hn : ∀ᶠ y in 𝓝 x, InAngle a b c y ∧ (area c a y = area c a x → y ∈ S)) :
    ∃ y ∈ S, InAngle a b c y ∧ area c a y = area c a x ∧ area a b x < area a b y := by
  let path (t : ℝ) := x + t • (c - a)
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto path (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [path] using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨d, hd, hnear⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hn)
  obtain ⟨t, hpos, hsmall⟩ := exists_between hd
  obtain ⟨hang, hS⟩ := hnear (show dist t 0 < d by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hpos])
  have he : area c a (path t) = area c a x := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he' : area a b (path t) = area a b x + t * area a b c := by
    simp only [path, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  exact ⟨path t, hS he, hang, he, he'.symm ▸ lt_add_of_pos_right _ (mul_pos hpos hturn)⟩

/-- If the angle contains an obstruction of positive height, one of
the terminals in the open angle attains its maximum height. -/
theorem peak (hs : IsCompact S) (law : PeakLaw S P) (h : Corner S a b c)
    (ex : ∃ x ∈ S, InAngle a b c x ∧ 0 < area c a x) :
    ∃ z ∈ P, InAngle a b c z ∧ 0 < area c a z ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z := by
  let T := closure {x ∈ S | InAngle a b c x}
  have hsub : T ⊆ S := closure_minimal (fun _ hx => hx.1) hs.isClosed
  have hT : IsCompact T := hs.of_isClosed_subset isClosed_closure hsub
  obtain ⟨x, hx, hangle, hpos⟩ := ex
  have hxT : x ∈ T := subset_closure ⟨hx, hangle⟩
  obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn ⟨x, hxT⟩ (area_continuous c a).continuousOn
  let F := {t ∈ T | area c a t = area c a y}
  have hF : IsCompact F := hT.of_isClosed_subset
    (isClosed_closure.inter (isClosed_eq (area_continuous c a) continuous_const))
    (fun _ ht => ht.1)
  obtain ⟨z, hz, hbest⟩ := hF.exists_isMaxOn ⟨y, hy, rfl⟩ (area_continuous a b).continuousOn
  have htop : ∀ t ∈ S, InAngle a b c t → area c a t ≤ area c a z := by
    intro t ht hang
    exact (hmax (show t ∈ T from subset_closure ⟨ht, hang⟩)).trans_eq hz.2.symm
  have hzpos := hpos.trans_le (htop x hx hangle)
  have hzang := strict_angle h hz.1 hzpos
  refine ⟨z, ?_, hzang, hzpos, htop⟩
  by_contra hn
  have hne : c ≠ a := by
    intro he
    have ht := h.turn
    rw [he] at ht
    simp [area, wedge] at ht
  have hnear : ∀ᶠ t in 𝓝 z, InAngle a b c t :=
    ((tendsto_order.mp ((area_continuous a b).continuousAt (x := z)).tendsto).1 0 hzang.1).and
      ((tendsto_order.mp ((area_continuous b c).continuousAt (x := z)).tendsto).1 0 hzang.2)
  have hline := law c a hne z (hsub hz.1) hn
    (hnear.mono (fun t ht hs' => htop t hs' ht))
  obtain ⟨w, hw, hwangle, he, hlt⟩ := level_step h.turn (hnear.and hline)
  exact hlt.not_ge (hbest (show w ∈ F from
    ⟨subset_closure ⟨hw, hwangle⟩, he.trans hz.2⟩))

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstacleChoice -/
section
/-!
The choice at a corner. A positive obstruction gives a highest terminal.
At height zero a terminal on the proposed side can itself be chosen.
In the remaining case the maximum law gives clearance along that side.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S : Set ℂ} {P : Finset ℂ} {a b c x : ℂ}

private theorem base_values (ht : 0 < area a b c) (hx : x ∈ openSegment ℝ a c) :
    InAngle a b c x ∧ area c a x = 0 := by
  obtain ⟨s, t, hs, ht', hsum, rfl⟩ := hx
  have hab : area a b (s • a + t • c) = t * area a b c := by
    rw [show s = 1 - t by linarith]
    simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hbc : area b c (s • a + t • c) = s * area a b c := by
    rw [show t = 1 - s by linarith]
    simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  refine ⟨⟨(mul_pos ht' ht).trans_eq hab.symm, (mul_pos hs ht).trans_eq hbc.symm⟩, ?_⟩
  linarith [split a b c (s • a + t • c), congrArg (fun r : ℝ => r * area a b c) hsum]

/-- In the absence of a terminal or a higher obstacle, every contact
in the open closing segment is locally confined to its line. -/
private theorem closing_clear (hs : IsClosed S) (line : MaxLaw S P) (ht : 0 < area a b c)
    (none : ∀ x ∈ openSegment ℝ a c, x ∉ P)
    (bound : ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) : Clear S a c := by
  intro x hx
  by_cases hxS : x ∈ S
  · obtain ⟨hang, he⟩ := base_values ht hx
    have hne : c ≠ a := by
      intro h
      rw [h] at ht
      simp [area, wedge] at ht
    have near : ∀ᶠ y in 𝓝 x, InAngle a b c y :=
      (Tendsto.eventually_lt tendsto_const_nhds (area_continuous a b).continuousAt hang.1).and
        (Tendsto.eventually_lt tendsto_const_nhds (area_continuous b c).continuousAt hang.2)
    have hmax := line c a hne x hxS (none x hx)
      (near.mono (fun y hy hyS => (bound y hyS hy).trans_eq he.symm))
    refine hmax.mono ?_
    intro y hy hyS
    rw [reverse a c y, hy hyS, he, neg_zero]
  · exact (eventually_mem_set.mpr (hs.isOpen_compl.mem_nhds hxS)).mono
      (fun _ hy hyS => (hy hyS).elim)

/-- Choose a terminal at maximum nonnegative height inside the angle
or certify that the closing side is clear and contains no terminal
in its relative interior. -/
theorem next_move (hs : IsCompact S) (law : PeakLaw S P) (line : MaxLaw S P)
    (h : Corner S a b c) :
    (∃ z ∈ P, InAngle a b c z ∧ 0 ≤ area c a z ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) ∨
    (Clear S a c ∧ (∀ x ∈ openSegment ℝ a c, x ∉ P) ∧
      ∀ x ∈ S, InAngle a b c x → area c a x ≤ 0) := by
  by_cases ex : ∃ x ∈ S, InAngle a b c x ∧ 0 < area c a x
  · obtain ⟨z, hz, hang, hp, htop⟩ := peak hs law h ex
    exact .inl ⟨z, hz, hang, hp.le, htop⟩
  have bound (x : ℂ) (hx : x ∈ S) (hang : InAngle a b c x) : area c a x ≤ 0 :=
    le_of_not_gt (fun hp => ex ⟨x, hx, hang, hp⟩)
  by_cases side : ∃ z ∈ openSegment ℝ a c, z ∈ P
  · obtain ⟨z, hz, hzP⟩ := side
    obtain ⟨hang, he⟩ := base_values h.turn hz
    exact .inl ⟨z, hzP, hang, he.ge, fun x hx hi => (bound x hx hi).trans_eq he.symm⟩
  have none (x : ℂ) (hx : x ∈ openSegment ℝ a c) : x ∉ P :=
    fun hp => side ⟨x, hx, hp⟩
  exact .inr ⟨closing_clear hs.isClosed line h.turn none bound, none, bound⟩

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstacleStep -/
section
/-! Pivoting one bank of a corner to a highest obstacle. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S : Set ℂ} {a b c z : ℂ}

private theorem step_area_product (a b c z x : ℂ) :
    area a b x * area b c z =
      area a b z * area b c x + area a b c * area z b x := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem step_area_mix (a b z w : ℂ) {t s : ℝ} (e : t + s = 1) :
    area a b (t • z + s • w) = t * area a b z + s * area a b w := by
  rw [show s = 1 - t by linarith]
  simp only [area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem area_above {p q x : ℂ} {r : ℝ} (h : r < area p q x) :
    ∀ᶠ y in 𝓝 x, r < area p q y :=
  Tendsto.eventually_lt tendsto_const_nhds (area_continuous p q).continuousAt h

/-- Every point of the open replacement bank is in the old angle
and strictly higher than the obstacle, so it has a neighborhood free of S. -/
private theorem pivot_clear (hz : InAngle a b c z)
    (high : ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) : Clear S z b := by
  intro x hx
  obtain ⟨t, s, ht, hs, e, rfl⟩ := hx
  have ha : 0 < area a b (t • z + s • b) := by
    rw [step_area_mix _ _ _ _ e, show area a b b = 0 by unfold area wedge; ring, mul_zero, add_zero]
    exact mul_pos ht hz.1
  have hb : 0 < area b c (t • z + s • b) := by
    rw [step_area_mix _ _ _ _ e, show area b c b = 0 by simp [area, wedge], mul_zero, add_zero]
    exact mul_pos ht hz.2
  have hc : area c a z < area c a (t • z + s • b) := by
    have h : area c a z < area c a b := by
      rw [cycle c a b]
      linarith [split a b c z, hz.1, hz.2]
    rw [step_area_mix _ _ _ _ e]
    linarith [mul_lt_mul_of_pos_left h hs, congrArg (fun r : ℝ => r * area c a z) e]
  filter_upwards [area_above ha, area_above hb, area_above hc] with y h₁ h₂ h₃
  intro hy
  exact (h₃.not_ge (high y hy ⟨h₁, h₂⟩)).elim

/-- Pivot from a to z inside the closed half-plane on the b side of ca. -/
theorem pivot (h : Corner S a b c) (hz : InAngle a b c z) (hn : 0 ≤ area c a z)
    (high : ∀ x ∈ S, InAngle a b c x → area c a x ≤ area c a z) :
    Corner S z b c ∧ ∀ x, InAngle z b c x → InAngle a b c x := by
  have turn : 0 < area a b c := by linarith only [hn, split a b c z, hz.1, hz.2]
  have sub (x : ℂ) (hx : InAngle z b c x) : InAngle a b c x := by
    refine ⟨?_, hx.2⟩
    apply pos_of_mul_pos_left _ hz.2.le
    rw [step_area_product]
    exact add_pos (mul_pos hz.1 hx.2) (mul_pos turn hx.1)
  refine ⟨⟨?_, pivot_clear hz high, h.bc, ?_⟩, sub⟩
  · rw [cycle z b c]
    exact hz.2
  · exact Eventually.mono h.empty fun x hx hs hi => hx hs (sub x hi)

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstacleFlat -/
section
/-! When a replacement side goes straight back along the next bank,
the two sides must coincide and the trail ends there. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Metric
open scoped Topology

variable {a b c d e x : ℂ} {S : Set ℂ}

private theorem flat_coordinates (a b c x : ℂ) :
    area b c x • a + area c a x • b + area a b x • c =
      (area b c x + area c a x + area a b x) • x := by
  apply Complex.ext <;>
    simp only [area, wedge, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem between_of_areas (zero : area a b x = 0)
    (left : 0 < area b c x) (right : 0 < area c a x) : x ∈ openSegment ℝ a b := by
  have he := flat_coordinates a b c x
  rw [zero, zero_smul, add_zero, add_zero] at he
  apply mem_openSegment_iff_div.mpr
  refine ⟨_, _, left, right, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, he,
    inv_smul_smul₀ (add_pos left right).ne']

/-- If d is strictly inside the clear side ac, a short step from d along
any outgoing bank stays on the line ac. A strict turn there is impossible. -/
private theorem no_turn_inside (h : Corner S a b c) (clean : Clear S a c)
    (flat : area a c d = 0) (hd : d ∈ openSegment ℝ a c)
    (turn : Corner S c d e) (out : segment ℝ d e ⊆ S) : False := by
  let f (s : ℝ) := d + s • (e-d)
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have tend : Filter.Tendsto f (𝓝 0) (𝓝 d) := by
    simpa [f] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp (tend.eventually (clean d hd))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr zero_lt_one)
  have mem : f s ∈ S := by
    apply out
    rw [segment_eq_image']
    exact ⟨s, ⟨hs.le, hs'.le.trans (min_le_right _ _)⟩, rfl⟩
  have he := near (show dist s 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hs'.trans_le (min_le_left _ _)) mem
  have det : area a c d * area b c (f s) =
      area a b c * area c d (f s) + area a c (f s) * area b c d := by
    simp only [area, wedge, Complex.sub_re, Complex.sub_im]
    ring
  have step : area c d (f s) = s * area c d e := by
    simp only [f, area, wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [flat, he, zero_mul, zero_mul, add_zero, step] at det
  exact (mul_pos h.turn (mul_pos hs turn.turn)).ne det

theorem flat_finish {a b c d t : ℂ} {L : List ℂ} {S : Set ℂ} {P : Finset ℂ}
    (ha : a ∈ P) (ht : t ∈ P) (h : Corner S a b c) (k : Corner S b c d)
    (rest : Trail S P c d L t) (clean : Clear S a c)
    (free : ∀ x ∈ openSegment ℝ a c, x ∉ P) (flat : area a c d = 0)
    (no : L ≠ [] → d ∉ P) : d = a ∧ L = [] ∧ t = a := by
  have hca : area c a d = 0 := by rw [reverse c a d, flat, neg_zero]
  rcases lt_trichotomy (area a b d) 0 with beyond | same | short
  · have hcd : area c d a = 0 := by rw [← cycle a c d, flat]
    have hdb : 0 < area d b a := by rw [cycle d b a, reverse b a d]; exact neg_pos.mpr beyond
    have hbc : 0 < area b c a := by rw [← cycle a b c]; exact h.turn
    exact (rest.first.free a (between_of_areas hcd hdb hbc) ha).elim
  · have he := flat_coordinates a b c d
    simp only [hca, same, zero_smul, add_zero] at he
    have eq : a = d := smul_right_injective ℂ k.turn.ne' he
    have empty : L = [] := by
      by_contra hn
      exact no hn (eq ▸ ha)
    subst L
    cases rest with
    | last => exact ⟨eq.symm, rfl, eq.symm⟩
  · have hd : d ∈ openSegment ℝ a c := by
      rw [openSegment_symm]
      exact between_of_areas hca short k.turn
    cases rest with
    | last => exact (free d hd ht).elim
    | step _ turn tail => exact (no_turn_inside h clean flat hd turn tail.first.sub).elim

end GilbertPollak.Plane.Gap
end
end

/-! ## Fill -/
section
/-! A finite triangulation recipe for a gap. The frontier starts at a terminal
a and continues through b to c. Removing b is permitted when the new
diagonal leaves a positive angle at the next junction. Introducing
a new terminal z instead strictly decreases the set of possible pivots.
All triangle signs refer to the development. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Finset
open scoped Classical
variable {S : Set ℂ} {P : Finset ℂ} {a b c d t : ℂ} {L : List ℂ}

/-- Read as a stack of triangles glued along a single free edge at each
step. The outer path lists the marks following a, including its endpoint.
In a closed residual triangle the outer path has no edges. -/
inductive Fill (P : Finset ℂ) : ℂ → ℂ → List ℂ → ℂ → List ℂ → Prop
  | triangle {a b c : ℂ} (turn : 0 < area a b c) :
      Fill P a b [c] c [c]
  | loop {a b c : ℂ} (turn : 0 < area a b c) :
      Fill P a b [c,a] a []
  | clip {a b c t : ℂ} {K L : List ℂ} (turn : 0 < area a b c)
      (rest : Fill P a c L t K) : Fill P a b (c::L) t K
  | insert {a b c z t : ℂ} {K L : List ℂ} (mark : z ∈ P) (turn : 0 < area a b c)
      (inside : InAngle a b c z) (rest : Fill P z b (c::L) t K) : Fill P a b (c::L) t (z::K)

def width (P : Finset ℂ) (a b c : ℂ) := (P.filter (InAngle a b c)).card

theorem narrower {z : ℂ} (hz : z ∈ P) (inside : InAngle a b c z)
    (sub : ∀ x, InAngle z b c x → InAngle a b c x) : width P z b c < width P a b c := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,sub x h'⟩
  intro h
  have hh := (mem_filter.mp (h (mem_filter.mpr ⟨hz,inside⟩))).2.1
  simp [area,wedge] at hh

theorem fill_corner (hs : IsCompact S) (law : PeakLaw S P) (line : MaxLaw S P)
    (ha : a ∈ P) (ht : t ∈ P) (h : Corner S a b c) (tail : Trail S P b c L t)
    (free : ∀ x ∈ (c::L).dropLast, x ∉ P) :
    ∃ K, Fill P a b (c::L) t K := by
  induction L generalizing a b c with
  | nil =>
    cases tail
    exact ⟨_, .triangle h.turn⟩
  | cons d L ih =>
    cases tail with
    | step _ k rest =>
      have free' : ∀ x ∈ (d::L).dropLast, x ∉ P :=
        fun x hx => free x (by rw [List.dropLast_cons_cons]; exact List.mem_cons.mpr (Or.inr hx))
      have hd : L ≠ [] → d ∉ P := by
        intro hL
        apply free' d
        cases L with
        | nil => exact (hL rfl).elim
        | cons => simp
      generalize hw : width P a b c = n
      induction n using Nat.strong_induction_on generalizing a with
      | h n lower =>
        rcases next_move hs law line h with ⟨z,hz,hz',hn,high⟩ | ⟨clean,unmarked,blank⟩
        · obtain ⟨g,inc⟩ := pivot h hz' hn high
          obtain ⟨K,hK⟩ := lower _ ((narrower hz hz' inc).trans_eq hw) hz g rfl
          exact ⟨_, .insert hz h.turn hz' hK⟩
        rcases advance h k clean rest.first.sub blank with g | ⟨flat,_⟩
        · obtain ⟨K,hK⟩ := ih ha g rest free'
          exact ⟨_, .clip h.turn hK⟩
        obtain ⟨rfl,rfl,rfl⟩ := flat_finish ha ht h k rest clean unmarked flat hd
        exact ⟨_,.loop h.turn⟩

theorem Fill.endpoints {K : List ℂ} (f : Fill P a b L t K) (ht : t ∈ P) :
    (∀ x ∈ K, x ∈ P) ∧ (a::K).getLast? = some t := by
  induction f with
  | triangle => simp [ht]
  | loop => simp
  | clip _ _ ih => exact ih ht
  | insert mark _ _ _ ih => simpa [mark] using ih ht

end GilbertPollak.Plane.Gap
end
end

/-! ## ObstacleLaw -/
section
/-!
Local maxima of signed area on a positive balanced tree.

At an interior point of a segment a local maximum requires constant
area along the segment. Its neighborhood in the level line then lies
on the segment. At a junction all three outward derivatives would have
to vanish, which is impossible for three balanced unit vectors.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Embedded
open Gap Set Metric Filter Rows
open scoped Classical Topology

variable {a b c d x y u v : ℂ} {P Q : Finset ℂ} {S U : Set ℂ}

private def Maximum (S : Set ℂ) (u v x : ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S → area u v y ≤ area u v x

private theorem area_diff (u v x y : ℂ) :
    area u v y - area u v x = wedge (v-u) (y-x) := by
  simp only [area, wedge, Complex.sub_re, Complex.sub_im]
  ring

private theorem wedge_scale (z w : ℂ) (s : ℝ) :
    wedge z (s • w) = s * wedge z w := by
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Local maximality bounds each outward derivative, however short the
neighborhood on which the inequality holds. -/
private theorem direction_le (h : Maximum S u v x) (hs : segment ℝ x y ⊆ S) :
    wedge (v-u) (y-x) ≤ 0 := by
  let f (t : ℝ) := x + t • (y-x)
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have tend : Tendsto f (𝓝 0) (𝓝 x) := by
    simpa [f] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (tend.eventually h)
  let t := min r 1 / 2
  have hp : 0 < min r 1 := lt_min hr zero_lt_one
  have ht : 0 < t := half_pos hp
  have ht' : t < min r 1 := half_lt_self hp
  have hmem : f t ∈ S := by
    apply hs
    rw [segment_eq_image']
    exact ⟨t, ⟨ht.le, ht'.le.trans (min_le_right _ _)⟩, rfl⟩
  have hclose : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ht'.trans_le (min_le_left _ _)
  have he := sub_nonpos.mpr (hlocal hclose hmem)
  change area u v (x + t • (y-x)) - area u v x ≤ 0 at he
  rw [area_diff, add_sub_cancel_left, wedge_scale] at he
  exact nonpos_of_mul_nonpos_right he ht

private theorem ray_le (h : Maximum S u v x) (hne : x ≠ y) (hs : segment ℝ x y ⊆ S) :
    wedge (v-u) (ray x y) ≤ 0 := by
  have hd := dist_pos.mpr hne
  have hn : (↑(dist x y) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : dist x y • ray x y = y-x := by
    rw [Complex.real_smul]
    exact mul_div_cancel₀ _ hn
  have hh := direction_le h hs
  rw [← he, wedge_scale] at hh
  exact nonpos_of_mul_nonpos_right hh hd

private theorem projection_sign {z w : ℂ} (hw : ‖w‖ = 1) (hz : wedge z w = 0) :
    dot z w = ‖z‖ ∨ dot z w = -‖z‖ := by
  have he : (dot z w)^2 + (wedge z w)^2 = ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold dot wedge
    linear_combination (z.re^2 + z.im^2) * norm_id hw
  rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

private theorem junction (hab : b ≠ a) (hbc : b ≠ c) (hbd : b ≠ d)
    (bal : ray b a + ray b c + ray b d = 0)
    (ha : segment ℝ b a ⊆ S) (hc : segment ℝ b c ⊆ S) (hd : segment ℝ b d ⊆ S)
    (hne : u ≠ v) (h : Maximum S u v b) : False := by
  have h₁ := ray_le h hab ha
  have h₂ := ray_le h hbc hc
  have h₃ := ray_le h hbd hd
  have hsum : wedge (v-u) (ray b a) + wedge (v-u) (ray b c) + wedge (v-u) (ray b d) = 0 := by
    calc
      _ = wedge (v-u) (ray b a + ray b c + ray b d) := by
        simp only [wedge, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by simp [bal, wedge]
  have hdot : dot (v-u) (ray b a) + dot (v-u) (ray b c) + dot (v-u) (ray b d) = 0 := by
    calc
      _ = dot (v-u) (ray b a + ray b c + ray b d) := by
        simp only [dot, Complex.add_re, Complex.add_im]
        ring
      _ = 0 := by simp [bal, dot]
  have pa := projection_sign (z := v-u) (ray_norm hab) (by linarith)
  have pc := projection_sign (z := v-u) (ray_norm hbc) (by linarith)
  have pd := projection_sign (z := v-u) (ray_norm hbd) (by linarith)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rcases pa with pa | pa <;> rcases pc with pc | pc <;> rcases pd with pd | pd <;>
    linarith only [pa, pc, pd, hdot, hp]

private def coord (d z : ℂ) := dot d z / ‖d‖^2

/-- On a line the orthogonal projection reconstructs the point. -/
private theorem reconstruct {d z : ℂ} (hd : d ≠ 0) (hz : wedge d z = 0) :
    coord d z • d = z := by
  have hp : ‖d‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  unfold coord
  unfold wedge at hz
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hp,
        Complex.sq_norm, Complex.normSq_apply]
    unfold dot
    linear_combination d.im * hz
  · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hp,
        Complex.sq_norm, Complex.normSq_apply]
    unfold dot
    linear_combination -d.re * hz

private theorem parallel {d z w : ℂ} (hd : d ≠ 0)
    (hz : wedge d z = 0) (hw : wedge d w = 0) : wedge z w = 0 := by
  rw [← reconstruct hd hz, ← reconstruct hd hw]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem on_segment (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b)
    (hne : u ≠ v) (h : Maximum (segment ℝ a b) u v x) :
    ∀ᶠ y in 𝓝 x, y ∈ segment ℝ a b ↔ area u v y = area u v x := by
  have hseg := openSegment_subset_segment ℝ a b hx
  have cv := convex_segment (𝕜 := ℝ) a b
  have ha := direction_le h (cv.segment_subset hseg (left_mem_segment ℝ a b))
  have hb := direction_le h (cv.segment_subset hseg (right_mem_segment ℝ a b))
  rw [openSegment_eq_image'] at hx
  obtain ⟨t, ht, he⟩ := hx
  have h₁ : wedge (v-u) (a-x) = -(t * wedge (v-u) (b-a)) := by
    rw [← he]
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h₂ : wedge (v-u) (b-x) = (1-t) * wedge (v-u) (b-a) := by
    rw [← he]
    simp only [wedge, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h₁, neg_nonpos] at ha
  rw [h₂] at hb
  have hw := le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr ht.2))
    (nonneg_of_mul_nonneg_right ha ht.1)
  have line (y : ℂ) (hy : y ∈ segment ℝ a b) : area u v y = area u v a := by
    rw [segment_eq_image'] at hy
    obtain ⟨s, _, rfl⟩ := hy
    rw [← sub_eq_zero, area_diff, add_sub_cancel_left, wedge_scale, hw, mul_zero]
  have hd := sub_ne_zero.mpr hab.symm
  have hproj : coord (b-a) (x-a) = t := by
    apply smul_left_injective ℝ hd
    have hcol : wedge (b-a) (x-a) = 0 := by
      rw [← he, add_sub_cancel_left, wedge_scale]
      simp [wedge, mul_comm]
    dsimp only
    rw [reconstruct hd hcol, ← he, add_sub_cancel_left]
  have hc : Continuous (fun y : ℂ => coord (b-a) (y-a)) := by
    unfold coord dot
    exact ((continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (Complex.continuous_im.comp (continuous_id.sub continuous_const)))).div_const _
  have near : ∀ᶠ y in 𝓝 x, coord (b-a) (y-a) ∈ Ioo (0 : ℝ) 1 :=
    (hc.continuousAt (x := x)).tendsto.eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (by rwa [hproj])))
  refine near.mono ?_
  intro y hy
  rw [line x hseg]
  refine ⟨line y, ?_⟩
  intro eq
  rw [← sub_eq_zero, area_diff] at eq
  have hz := parallel (sub_ne_zero.mpr hne.symm) hw eq
  rw [segment_eq_image']
  refine ⟨_, Ioo_subset_Icc_self hy, ?_⟩
  dsimp only
  rw [reconstruct hd hz, add_sub_cancel]

/-- Include points outside the piece in the local assertion. This lets
us combine pieces at a fork while retaining the same test point. -/
private def Regular (S : Set ℂ) (P : Finset ℂ) : Prop :=
  IsCompact S ∧ ∀ u v : ℂ, u ≠ v → ∀ x, x ∉ P → Maximum S u v x →
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S ∧ area u v y = area u v x

private theorem regular_segment (hab : a ≠ b) : Regular (segment ℝ a b) {a, b} := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  refine ⟨hc, ?_⟩
  intro u v huv x hx hm
  by_cases hs : x ∈ segment ℝ a b
  · have ha : a ≠ x := fun e => hx (by simp [e])
    have hb : b ≠ x := fun e => hx (by simp [e])
    have ho := mem_openSegment_of_ne_left_right ha hb hs
    refine (on_segment hab ho huv hm).mono ?_
    intro y hy
    simp only [hs, true_and, hy]
  · have he : ∀ᶠ y in 𝓝 x, y ∉ segment ℝ a b := hc.isClosed.isOpen_compl.mem_nhds hs
    exact he.mono fun y hy => by simp [hy, hs]

private theorem unite (hs : Regular S P) (hu : Regular U Q) :
    Regular (S ∪ U) (P ∪ Q) := by
  refine ⟨hs.1.union hu.1, ?_⟩
  intro u v hne x hx hm
  have ma : Maximum S u v x := hm.mono fun y hy hyS => hy (Or.inl hyS)
  have mb : Maximum U u v x := hm.mono fun y hy hyU => hy (Or.inr hyU)
  have ha := hs.2 u v hne x (fun hp => hx (Finset.mem_union_left _ hp)) ma
  have hb := hu.2 u v hne x (fun hq => hx (Finset.mem_union_right _ hq)) mb
  refine (ha.and hb).mono ?_
  rintro y ⟨hy, hy'⟩
  rw [mem_union, mem_union, hy, hy', or_and_right]

variable {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges} {l : ℝ}

private theorem initial_segment (T : Embedded u p X Y i j E a b P l S) :
    segment ℝ a b ⊆ S := by
  cases T with
  | tip => exact Subset.rfl
  | fork => exact subset_union_left

private theorem regular (T : Embedded u p X Y i j E a b P l S) :
    Regular S (insert a P) := by
  induction T with
  | tip h => exact regular_segment h
  | @fork i k j E F a b c d P Q l r S U h he L R hd bal hp _ _ ih ir =>
    have H := unite (regular_segment h) (unite ih ir)
    refine ⟨H.1, ?_⟩
    intro w z hwz x hx hm
    by_cases hxb : x = b
    · subst x
      exfalso
      refine junction h.symm L.layout.full.ne R.layout.full.ne bal ?_ ?_ ?_ hwz hm
      · rw [segment_symm]
        exact subset_union_left
      · exact fun _ hy => Or.inr (Or.inl (initial_segment L hy))
      · exact fun _ hy => Or.inr (Or.inr (initial_segment R hy))
    · have hxa : x ≠ a := fun e => hx (by simp [e])
      have hP : x ∉ P := fun e => hx (Finset.mem_insert_of_mem (Finset.mem_union_left _ e))
      have hQ : x ∉ Q := fun e => hx (Finset.mem_insert_of_mem (Finset.mem_union_right _ e))
      exact H.2 w z hwz x (by simp [hxa, hxb, hP, hQ]) hm

/-- The obstacle formed by a full embedded tree is compact. Near a
nonterminal local maximum it coincides with the area level line. -/
theorem obstacle_laws (T : Embedded u p X Y i j E a b P l S) :
    IsCompact S ∧ Gap.MaxLaw S (insert a P) ∧ Gap.PeakLaw S (insert a P) := by
  obtain ⟨hc, law⟩ := regular T
  refine ⟨hc, ?_, ?_⟩
  · intro w z hwz x _ hn hm
    exact (law w z hwz x hn hm).mono fun _ he hy => (he.mp hy).2
  · intro w z hwz x hx hn hm
    exact (law w z hwz x hn hm).mono fun _ he hy => he.mpr ⟨hx, hy⟩

end GilbertPollak.Plane.Embedded
end
end

/-! ## FrameEdge -/
section
/-!
The initial edge of an embedded branch, in either traversal direction.
The remaining subtrees are compact and touch the initial segment only
at its far endpoint. Hence every point of the open edge has a
neighborhood in which the obstacle stays on the developed edge line.
-/

set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Rows Set
open scoped Classical Topology

variable {a b u : ℂ} {P : Finset ℂ} {S : Set ℂ}

private theorem reverse_frame_step (h : Gap.Step S P a b) : Gap.Step S P b a := by
  refine ⟨h.ne.symm, ?_, ?_, ?_⟩
  · rw [segment_symm]
    exact h.sub
  · intro x hx
    rw [openSegment_symm] at hx
    refine (h.clean x hx).mono ?_
    intro y hy hS
    rw [Gap.reverse, hy hS, neg_zero]
  · intro x hx
    rw [openSegment_symm] at hx
    exact h.free _ hx

private theorem area_zero_of_segment {y : ℂ} (hy : y ∈ segment ℝ a b) :
    Gap.area a b y = 0 := by
  rw [segment_eq_image'] at hy
  obtain ⟨t, _, rfl⟩ := hy
  rw [Gap.area, add_sub_cancel_left]
  simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- R is the remainder of the branch. For a single edge it is empty.
At a fork it is the union of the two child obstacles. -/
private theorem frame_with_remainder {R : Set ℂ}
    (hne : a ≠ b) (hc : IsCompact R)
    (apart : ∀ x ∈ segment ℝ a b, x ∈ R → x = b)
    (ends : ∀ x ∈ P, x = b ∨ x ∈ R) :
    IsCompact (segment ℝ a b ∪ R) ∧
    (∀ x ∈ insert a P, x ∈ segment ℝ a b ∪ R) ∧ a ∉ P ∧
    Gap.Step (segment ℝ a b ∪ R) (insert a P) a b ∧
    Gap.Step (segment ℝ a b ∪ R) (insert a P) b a := by
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have avoid {x : ℂ} (hx : x ∈ openSegment ℝ a b) : x ≠ a ∧ x ≠ b ∧ x ∉ R := by
    have ha : x ≠ a := fun e => hne (left_mem_openSegment_iff.mp (e ▸ hx))
    have hb : x ≠ b := fun e => hne (right_mem_openSegment_iff.mp (e ▸ hx))
    exact ⟨ha, hb, fun hR => hb (apart x (openSegment_subset_segment ℝ _ _ hx) hR)⟩
  have edge : Gap.Step (segment ℝ a b ∪ R) (insert a P) a b := by
    refine ⟨hne, subset_union_left, ?_, ?_⟩
    · intro x hx
      have hn : ∀ᶠ y in 𝓝 x, y ∉ R :=
        hc.isClosed.isOpen_compl.mem_nhds (avoid hx).2.2
      refine hn.mono ?_
      intro y hy h
      exact area_zero_of_segment (Or.resolve_right h hy)
    · intro x hx hxP
      obtain ⟨ha, hb, hR⟩ := avoid hx
      rcases Finset.mem_insert.mp hxP with he | h
      · exact ha he
      · exact (ends x h).elim hb hR
  refine ⟨hs.union hc, ?_, ?_, edge, reverse_frame_step edge⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Or.inl (left_mem_segment ℝ _ _)
    rcases ends x h with rfl | hR
    · exact Or.inl (right_mem_segment ℝ _ _)
    · exact Or.inr hR
  · intro ha
    exact (ends a ha).elim hne (fun h => hne (apart _ (left_mem_segment ℝ _ _) h))

variable {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges} {l : ℝ}

/-- The whole branch is compact and contains the anchor and all leaves.
Its initial edge is an unobstructed step in both directions. -/
theorem Embedded.frame_edge (T : Embedded u p X Y i j E a b P l S) :
    IsCompact S ∧ (∀ x ∈ insert a P, x ∈ S) ∧ a ∉ P ∧
      Gap.Step S (insert a P) a b ∧ Gap.Step S (insert a P) b a := by
  induction T with
  | @tip i a b h _ _ =>
    simpa only [union_empty] using
      frame_with_remainder (P := {b}) h isCompact_empty
        (fun _ _ hR => hR.elim) (fun _ hx => Or.inl (Finset.mem_singleton.mp hx))
  | @fork i k j E F a b c d P Q l r S U h _ _ _ _ _ _ _ stem ih ir =>
    apply frame_with_remainder h (ih.1.union ir.1) stem
    intro x hx
    right
    rcases Finset.mem_union.mp hx with hP | hQ
    · exact Or.inl (ih.2.1 _ (Finset.mem_insert_of_mem hP))
    · exact Or.inr (ir.2.1 _ (Finset.mem_insert_of_mem hQ))

/-- A branch with more than one leaf starts with a fork at b. Neither
child can contain its own anchor among its leaves. -/
theorem Embedded.no_fork (T : Embedded u p X Y i j E a b P l S) (hs : 1 < P.card) :
    b ∉ insert a P := by
  cases T with
  | tip => simp at hs
  | fork h _ left right _ _ _ _ _ =>
    intro hb
    rcases Finset.mem_insert.mp hb with he | hp
    · exact h he.symm
    · exact (Finset.mem_union.mp hp).elim left.frame_edge.2.2.1 right.frame_edge.2.2.1

end GilbertPollak.Plane
end
end

/-! ## Recipe -/
section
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
end
end

/-! ## ExtendTrail -/
section
/-! Transporting a bank past a new branch and joining consecutive banks. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Gap
open Set Filter
open scoped Topology

variable {S U : Set ℂ} {P Q : Finset ℂ} {a b t o : ℂ} {L : List ℂ}

private theorem away {x : ℂ} (hu : IsClosed U) (out : x ∉ U) :
    ∀ᶠ y in 𝓝 x, y ∈ S ∪ U → y ∈ S := by
  filter_upwards [hu.isOpen_compl.mem_nhds (show x ∈ Uᶜ from out)] with y hy
  exact fun h => h.resolve_right hy

theorem Step.extend (h : Step S P a b) (hu : IsClosed U)
    (meet : ∀ x ∈ S, x ∈ U → x = o) (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U)
    (endpt : o ∈ P) : Step (S ∪ U) Q a b := by
  have out (x : ℂ) (hx : x ∈ openSegment ℝ a b) : x ∉ U := by
    intro hxu
    have eq := meet x (h.sub (openSegment_subset_segment ℝ a b hx)) hxu
    exact h.free x hx (eq.symm ▸ endpt)
  refine ⟨h.ne, fun _ hx => Or.inl (h.sub hx), ?_, ?_⟩
  · intro x hx
    filter_upwards [h.clean x hx, away (S := S) hu (out x hx)] with y hy hs
    exact fun h' => hy (hs h')
  · intro x hx hq
    exact (term x hq).elim (h.free x hx) (out x hx)

/-- The new branch meets the old tree only at a marked point. That point
may be an endpoint of the trail, but cannot be a turning vertex. -/
theorem Trail.extend (h : Trail S P a b L t) (hu : IsClosed U)
    (meet : ∀ x ∈ S, x ∈ U → x = o) (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U)
    (endpt : o ∈ P) (no : ∀ x, x ∈ L.dropLast → x ≠ o)
    (nb : b = o → L = []) : Trail (S ∪ U) Q a b L t := by
  induction h with
  | last edge => exact .last (edge.extend hu meet term endpt)
  | @step a b c t L edge corner rest ih =>
    have out : b ∉ U := fun hb =>
      List.cons_ne_nil _ _ (nb (meet b (edge.sub (right_mem_segment ℝ a b)) hb))
    have left := edge.extend hu meet term endpt
    have right := rest.first.extend hu meet term endpt
    refine .step left ⟨corner.turn, left.clean, right.clean, ?_⟩ (ih ?_ ?_)
    · filter_upwards [corner.empty, away (S := S) hu out] with y hy hs
      exact fun h' => hy (hs h')
    · intro x hx
      apply no x
      cases L with
      | nil => simp at hx
      | cons d K => exact List.mem_cons_of_mem _ hx
    · intro hc
      cases L with
      | nil => rfl
      | cons d K => exact (no c (by simp) hc).elim

/-- Joining two trails requires just the new corner at the shared end. -/
theorem Trail.concat {x y : ℂ} {K : List ℂ} (h : Trail S P a b L x)
    (g : Trail S P x y K t)
    (turn : ∀ z, (a::b::L).dropLast.getLast? = some z → Corner S z x y) :
    Trail S P a b (L ++ y::K) t := by
  induction h with
  | last edge => exact .step edge (turn _ rfl) g
  | step edge corner rest ih =>
    refine .step edge corner (ih g ?_)
    intro z hz
    apply turn z
    simpa only [List.dropLast_cons_cons, List.getLast?_cons_cons] using hz

end GilbertPollak.Plane.Gap
end
end

/-! ## ForkSector -/
section
/-!
The three sectors of a fork in an embedded full tree. The reciprocal
triangle determines the cyclic orientation. Near the junction the
embedding leaves only the three initial segments.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
namespace Embedded

open scoped Topology
open Gap

variable {u : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j k : ℕ}
    {a b c d : ℂ} {E F : Rows.Edges} {P Q : Finset ℂ} {l r : ℝ} {S U : Set ℂ}

private theorem segment_closed (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (continuous_const.add
    (continuous_id.smul continuous_const))).isClosed

private theorem drawing_closed (T : Embedded u p X Y i j E a b P l S) : IsClosed S := by
  induction T with
  | tip => exact segment_closed _ _
  | fork _ _ _ _ _ _ _ _ _ hl hr => exact (segment_closed _ _).union (hl.union hr)

/-- The compact branches beyond the first segment miss the anchor. -/
private theorem near_anchor (T : Embedded u p X Y i j E a b P l S) :
    ∀ᶠ x in 𝓝 a, x ∈ S → x ∈ segment ℝ a b := by
  cases T with
  | tip => exact Filter.Eventually.of_forall (fun _ hx => hx)
  | @fork i k j E F a b c d P Q l r S U h _ tl tr _ _ _ _ stem =>
    have hn : a ∉ S ∪ U := fun ha => h (stem a (left_mem_segment ℝ a b) ha)
    have ho := (tl.drawing_closed.union tr.drawing_closed).isOpen_compl
    exact (Filter.eventually_mem_set.mpr (ho.mem_nhds hn)).mono
      (fun _ hx hmem => hmem.resolve_right hx)

/-- The wedge of the two child rays is the positive determinant
increment times the hexagon inradius. -/
private theorem child_wedge (hu : ‖u‖ = 1)
    (tl : Embedded u p X Y i k E b c P l S)
    (tr : Embedded u p X Y k j F b d Q r U)
    (pos : Rows.det X Y i j < Rows.det X Y i k + Rows.det X Y k j) :
    0 < wedge (ray b c) (ray b d) := by
  rw [← tl.layout.base, ← tr.layout.base, vec_sub, vec_sub, wedge_vec hu]
  apply mul_pos rho_pos
  have hn : 0 < (X i - X k) * (Y k - Y j) - (Y i - Y k) * (X k - X j) := by
    unfold Rows.det at pos
    linarith
  exact_mod_cast hn

private theorem cyclic_wedge {x y z : ℂ} (bal : x + y + z = 0) :
    wedge x y = wedge y z ∧ wedge z x = wedge y z := by
  have hx : x = -(y+z) := calc
    x = (x+y+z) - (y+z) := by abel
    _ = -(y+z) := by rw [bal, zero_sub]
  rw [hx]
  simp only [wedge, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
  constructor <;> ring

private theorem ray_scale {x y : ℂ} (h : x ≠ y) : y-x = dist x y • ray x y := by
  have hn : (↑(dist x y) : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr h).ne'
  rw [Complex.real_smul, ray, mul_div_cancel₀ _ hn]

private theorem positive_turn (ha : b ≠ a) (hc : b ≠ c)
    (h : 0 < wedge (ray b a) (ray b c)) : 0 < area c b a := by
  rw [cycle, area, ray_scale ha, ray_scale hc]
  have he (v w : ℂ) (s t : ℝ) : wedge (s • v) (t • w) = s * t * wedge v w := by
    simp only [wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he]
  exact mul_pos (mul_pos (dist_pos.mpr ha) (dist_pos.mpr hc)) h

private theorem segment_area {x : ℂ} (c : ℂ) (hx : x ∈ segment ℝ b d) :
    ∃ t : ℝ, 0 ≤ t ∧ area b c x = t * area b c d := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t, ht.1, ?_⟩
  simp only [area, add_sub_cancel_left, wedge, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem rotate_or {A B C : Prop} (h : A ∨ B ∨ C) : B ∨ C ∨ A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- The two boundary rays give area zero. The third ray lies on the
other side of the supporting line of the incoming edge. -/
private theorem avoids_angle {x : ℂ} (ht : 0 < area d b c)
    (hx : x ∈ segment ℝ b a ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ b d) :
    ¬ InAngle c b a x := by
  rintro ⟨hc, ha⟩
  rcases hx with hx | hx | hx
  · obtain ⟨t, _, he⟩ := segment_area a hx
    have hz : area b a a = 0 := by unfold area wedge; ring
    rw [he, hz, mul_zero] at ha
    exact lt_irrefl _ ha
  · obtain ⟨t, _, he⟩ := segment_area c hx
    have hz : area b c c = 0 := by unfold area wedge; ring
    rw [reverse, he, hz, mul_zero, neg_zero] at hc
    exact lt_irrefl _ hc
  · obtain ⟨t, ht₀, he⟩ := segment_area c hx
    rw [reverse, he] at hc
    rw [cycle] at ht
    exact hc.not_ge (neg_nonpos.mpr (mul_nonneg ht₀ ht.le))

/-- The order on the reciprocal triangle fixes all three strict turns.
The corresponding open sectors are locally free of the whole fork. -/
theorem fork_angles (hu : ‖u‖ = 1) (hab : a ≠ b)
    (tl : Embedded u p X Y i k E b c P l S)
    (tr : Embedded u p X Y k j F b d Q r U)
    (bal : ray b a + ray b c + ray b d = 0)
    (pos : Rows.det X Y i j < Rows.det X Y i k + Rows.det X Y k j) :
    let V := segment ℝ a b ∪ (S ∪ U)
    (0 < area c b a ∧ Vacant V c b a) ∧ (0 < area d b c ∧ Vacant V d b c) ∧
      (0 < area a b d ∧ Vacant V a b d) := by
  have hbc := tl.layout.full.ne
  have hbd := tr.layout.full.ne
  have hw := child_wedge hu tl tr pos
  obtain ⟨hw₁, hw₂⟩ := cyclic_wedge bal
  have h₁ := positive_turn hab.symm hbc (by rwa [hw₁])
  have h₂ := positive_turn hbc hbd hw
  have h₃ := positive_turn hbd hab.symm (by rwa [hw₂])
  let V := segment ℝ a b ∪ (S ∪ U)
  have hnear : ∀ᶠ x in 𝓝 b, x ∈ V →
      x ∈ segment ℝ b a ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ b d := by
    refine (tl.near_anchor.and tr.near_anchor).mono ?_
    rintro x ⟨hl, hr⟩ (hx | hx | hx)
    · exact Or.inl (by rwa [segment_symm])
    · exact Or.inr (Or.inl (hl hx))
    · exact Or.inr (Or.inr (hr hx))
  exact ⟨⟨h₁, hnear.mono (fun _ h hx => avoids_angle h₂ (h hx))⟩,
    ⟨h₂, hnear.mono (fun _ h hx => avoids_angle h₃ (rotate_or (h hx)))⟩,
    ⟨h₃, hnear.mono (fun _ h hx => avoids_angle h₁ (rotate_or (rotate_or (h hx))))⟩⟩

end Embedded
end GilbertPollak.Plane
end
end

/-! ## Contour -/
section
/-! Contour traversal of an embedded full tree. Each gap is followed
in the direction that keeps its vacant sector on the left. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap Rows
open scoped Classical

namespace Contour

variable {S U : Set ℂ} {P Q : Finset ℂ} {a b t o x y z : ℂ} {L K : List ℂ}

/-- A trail together with the exclusion of marked points at its turns. -/
private structure Bank (S : Set ℂ) (P : Finset ℂ) (a b : ℂ) (L : List ℂ) (t : ℂ) :
    Prop where
  trail : Trail S P a b L t
  avoid : ∀ z ∈ (b::L).dropLast, z ∉ P

private theorem single (e : Step S P a b) : Bank S P a b [] b :=
  ⟨.last e, by simp⟩

private theorem vertices (h : Trail S P a b L t) : ∀ z ∈ (b::L).dropLast, z ∈ S := by
  induction h with
  | last => simp
  | @step a b c t L edge _ _ ih =>
    intro z hz
    rw [List.dropLast_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact edge.sub (right_mem_segment ℝ _ _)
    · exact ih z hz

private theorem ends (h : Trail S P a b L t) :
    (b::L).dropLast ++ [t] = b::L := by
  induction h with
  | last => rfl
  | step _ _ _ ih => rw [List.dropLast_cons_cons, List.cons_append, ih]

private theorem previous (h : Trail S P a b L t) (y : ℂ) :
    (a::b::(L ++ [y])).dropLast.getLast? = some t := by
  change ((a::b::L) ++ [y]).dropLast.getLast? = some t
  rw [List.dropLast_append_cons]
  simp only [List.dropLast_singleton, List.append_nil, List.getLast?_cons_cons]
  exact List.getLast?_eq_some_iff.mpr ⟨_, (ends h).symm⟩

private theorem last_step (h : Trail S P a b L t)
    (prev : (a::b::L).dropLast.getLast? = some z) : Step S P z t := by
  induction h with
  | @last a b edge =>
    have hz : a = z := Option.some.inj prev
    exact hz ▸ edge
  | step _ _ _ ih =>
    apply ih
    simpa only [List.dropLast_cons_cons, List.getLast?_cons_cons] using prev

/-- Only the common endpoint becomes a new internal vertex. -/
private theorem Bank.join (h : Bank S P a b L x) (g : Bank S P x y K t)
    (hx : x ∉ P) (prev : (a::b::L).dropLast.getLast? = some z)
    (angle : 0 < area z x y ∧ Vacant S z x y) : Bank S P a b (L ++ y::K) t := by
  refine ⟨h.trail.concat g.trail ?_, ?_⟩
  · intro w hw
    have eq := Option.some.inj (hw.symm.trans prev)
    subst w
    exact ⟨angle.1, (last_step h.trail prev).clean, g.trail.first.clean, angle.2⟩
  · intro w hw
    change w ∈ ((b::L) ++ y::K).dropLast at hw
    rw [List.dropLast_append_cons, List.mem_append] at hw
    rcases hw with hw | hw
    · rw [← ends h.trail, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact h.avoid w hw
      · exact hx
    · exact g.avoid w hw

private def Enlarges (S U : Set ℂ) (P Q : Finset ℂ) : Prop :=
  ∀ ⦃a b : ℂ⦄ ⦃L : List ℂ⦄ ⦃t : ℂ⦄, Bank S P a b L t → Bank U Q a b L t

private theorem Enlarges.route (h : Enlarges S U P Q)
    (r : ∃ (x : ℂ) (L : List ℂ), Trail S P a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ P) ∧ L ≠ []) :
    ∃ (x : ℂ) (L : List ℂ), Trail U Q a x L t ∧
      (∀ z ∈ (x::L).dropLast, z ∉ Q) ∧ L ≠ [] := by
  obtain ⟨b, L, tr, avoid, ne⟩ := r
  have f := h (Bank.mk tr avoid)
  exact ⟨b, L, f.trail, f.avoid, ne⟩

private theorem enlarge (hu : IsClosed U) (meet : ∀ x ∈ S, x ∈ U → x = o)
    (term : ∀ x ∈ Q, x ∈ P ∨ x ∈ U) (endpt : o ∈ P) :
    Enlarges S (S ∪ U) P Q := by
  intro a b L t h
  have ne (w : ℂ) (hw : w ∈ (b::L).dropLast) : w ≠ o :=
    fun eq => h.avoid w hw (eq.symm ▸ endpt)
  refine ⟨h.trail.extend hu meet term endpt ?_ ?_, ?_⟩
  · intro w hw
    apply ne w
    cases L with
    | nil => simp at hw
    | cons c K => exact List.mem_cons_of_mem _ hw
  · intro hb
    cases L with
    | nil => rfl
    | cons c K => exact (ne b (by simp) hb).elim
  · intro w hw hq
    rcases term w hq with hp | hu'
    · exact h.avoid w hw hp
    · exact ne w hw (meet w (vertices h.trail w hw) hu')

/-- Add the stem and the other child at once. This preserves even the
two banks incident to the root of the child. -/
private theorem grow_fork (P : Finset ℂ) (hu : IsClosed U)
    (leaves : ∀ x ∈ insert b Q, x ∈ U)
    (siblings : ∀ x ∈ S, x ∈ U → x = b)
    (stem : ∀ x ∈ segment ℝ a b, x ∈ S ∪ U → x = b) :
    Enlarges S (segment ℝ a b ∪ (S ∪ U)) (insert b P) (insert a (P ∪ Q)) := by
  have hseg : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (continuous_const.add
      (continuous_id.smul continuous_const))).isClosed
  rw [Set.union_left_comm]
  refine enlarge (hseg.union hu) ?_ ?_ (mem_insert_self _ _)
  · intro x hx hh
    rcases hh with hh | hh
    · exact stem x hh (Or.inl hx)
    · exact siblings x hx hh
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inr (Or.inl (left_mem_segment ℝ _ _))
    rcases mem_union.mp hx with hx | hx
    · exact Or.inl (mem_insert_of_mem hx)
    · exact Or.inr (Or.inr (leaves x (mem_insert_of_mem hx)))

end Contour

open Contour

variable {u a b : ℂ} {p : ℕ → ℂ} {X Y : ℕ → ℤ} {i j : ℕ} {E : Edges}
  {P : Finset ℂ} {l : ℝ} {S : Set ℂ}

/-- In the two routes incident to the anchor the neighbor of the anchor
is the first junction of the tree. Each internal route includes at
least one junction where two child banks have been joined. -/
theorem Embedded.routes (T : Embedded u p X Y i j E a b P l S) (hu : ‖u‖ = 1) :
    (∃ (x : ℂ) (L : List ℂ), Gap.Trail S (insert a P) (p (i+1)) x L a ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧
      (p (i+1)::x::L).dropLast.getLast? = some b) ∧
    (∃ L, Gap.Trail S (insert a P) a b L (p j) ∧
      ∀ z ∈ (b::L).dropLast, z ∉ insert a P) ∧
    ∀ k, i < k → k < j → ∃ (x : ℂ) (L : List ℂ),
      Gap.Trail S (insert a P) (p (k+1)) x L (p k) ∧
      (∀ z ∈ (x::L).dropLast, z ∉ insert a P) ∧ L ≠ [] := by
  induction T with
  | @tip i a b hab leaf base =>
    obtain ⟨_, _, _, ab, ba⟩ :=
      (Embedded.tip (X := X) (Y := Y) (u := u) hab leaf base).frame_edge
    rw [leaf]
    refine ⟨⟨a, [], .last ba, by simp, rfl⟩, ⟨[], .last ab, by simp⟩, ?_⟩
    intro k hk hk'
    omega
  | @fork i k j E F a b c d P Q l r S U hab base tl tr dis bal pos sib stem ih ir =>
    obtain ⟨_, _, _, ab, ba⟩ :=
      (Embedded.fork hab base tl tr dis bal pos sib stem).frame_edge
    obtain ⟨sc, ps, bp, _, _⟩ := tl.frame_edge
    obtain ⟨uc, qu, bq, _, _⟩ := tr.frame_edge
    have omitB : b ∉ insert a (P ∪ Q) := by simp [hab.symm, bp, bq]
    have gl := grow_fork P uc.isClosed qu sib stem
    have gr : Enlarges U (segment ℝ a b ∪ (S ∪ U)) (insert b Q) (insert a (P ∪ Q)) := by
      rw [Set.union_comm S U, Finset.union_comm P Q]
      exact grow_fork Q sc.isClosed ps (fun x hx hy => sib x hy hx)
        (fun x hx hy => stem x hx (Or.symm hy))
    obtain ⟨turnL, turnM, turnR⟩ := Embedded.fork_angles hu hab tl tr bal pos
    obtain ⟨⟨x, L, enterL, freeL, prevL⟩, ⟨K, exitL, avoidL⟩, midL⟩ := ih
    obtain ⟨⟨y, M, enterR, freeR, prevR⟩, ⟨N, exitR, avoidR⟩, midR⟩ := ir
    have left := gl (Bank.mk enterL freeL)
    have inwards := left.join (Contour.single ba) omitB prevL turnL
    have outwards := (Contour.single ab).join (gr (Bank.mk exitR avoidR))
      omitB (z := a) rfl turnR
    refine ⟨⟨x, L ++ [a], inwards.trail, inwards.avoid, previous left.trail a⟩,
      ⟨d::N, outwards.trail, outwards.avoid⟩, ?_⟩
    intro m hm hm'
    rcases lt_trichotomy m k with lt | eq | gt
    · exact gl.route (midL m hm lt)
    · subst m
      have middle := (gr (Bank.mk enterR freeR)).join (gl (Bank.mk exitL avoidL))
        omitB prevR turnM
      exact ⟨y, M ++ c::K, middle.trail, middle.avoid, by simp⟩
    · exact gr.route (midR m gt hm')

end GilbertPollak.Plane
end
end

/-! ## Construction -/
section
/-! Every nontrivial embedded layout has a finite collection of positively
oriented triangle recipes, one for each bank in contour order. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ}
  (R : Reciprocal a b P l)

private theorem finish_nil {s t : ℂ} (h : Trail S P a s [] t) : s = t := by
  cases h
  rfl

theorem Reciprocal.bank (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) (i : ℕ) (hi : i ≤ R.n) :
    Gap.Bank S (insert a P) (R.p (Network.nextMark R.n i)) (R.p i) := by
  obtain ⟨⟨x,L,left,free,prev⟩,⟨K,right,avoid⟩,middle⟩ := T.routes R.hu
  have nb : b ∉ insert a P := T.no_fork (by
    rw [card_insert_of_notMem T.frame_edge.2.2.1] at many
    omega)
  rcases hi.eq_or_lt with rfl | lt
  · rw [show Network.nextMark R.n R.n = 0 by simp [Network.nextMark], R.root]
    refine ⟨b,K,right,avoid,?_⟩
    rintro rfl
    have eq : b = R.p R.n := finish_nil right
    exact nb (eq.symm ▸ R.site_mem le_rfl)
  rw [show Network.nextMark R.n i = i+1 by simp [Network.nextMark,lt]]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [R.root]
    refine ⟨x,L,left,free,?_⟩
    rintro rfl
    have eq : R.p 1 = b := by simpa using prev
    exact nb (eq ▸ R.site_mem lt)
  exact middle i pos lt

theorem Reciprocal.recipes (T : Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S)
    (many : 3 < (insert a P).card) : Recipes R S := by
  intro i hi
  have hn := R.layout.disk.lt
  have hnext : Network.nextMark R.n i ≤ R.n := by unfold Network.nextMark; split <;> omega
  have ne : R.p (Network.nextMark R.n i) ≠ R.p i := by
    intro he
    have eq := R.sites_distinct T.frame_edge.2.2.1 ⟨Nat.zero_le _,hnext⟩ ⟨Nat.zero_le _,hi⟩ he
    unfold Network.nextMark at eq
    split at eq <;> omega
  exact T.fill_bank (R.site_mem hnext) (R.site_mem hi) ne (R.bank T many i hi)

end GilbertPollak.Plane
end
end

/-! ## Main -/
section
/-!
A reduction to realizing the finite triangle recipes as a polygonal
surface. The final proof in Inequality.lean constructs the geometry
directly from plans that follow the tree contour.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

/-- A sufficient gluing condition. Glue each cap along its tree bank.
Only the banks are identified, even when other developed points agree.
The construction of Recipes for every such layout is a separate theorem. -/
def GluingLemma : Prop :=
  ∀ (a b : ℂ) (P : Finset ℂ) (l : ℝ) (R : Reciprocal a b P l) (S : Set ℂ),
    a ∉ P → 3 < (insert a P).card →
    Embedded R.u R.p R.X R.Y 0 R.n R.E a b P l S → Recipes R S → HasSurface R

theorem surface_of_gluing (glue : GluingLemma) : SurfaceLemma := by
  rintro a b P l R ha hm ⟨S,T⟩
  exact glue a b P l R S ha hm T (R.recipes T hm)

/-- Conditional Euclidean Gilbert–Pollak inequality, for every cardinality. -/
theorem gilbert_pollak_of_gluing (glue : GluingLemma) :
    ∀ T : Finset ℂ, Real.sqrt 3 / 2 * mst T ≤ steiner T :=
  gilbert_pollak_of_surfaces (surface_of_gluing glue)

/-- The unconditional reduction includes a finite triangle recipe for
each bank, even in a hypothetical counterexample. -/
theorem gluing_obstruction (h : ¬ Conjecture) :
    ∃ (T : Finset ℂ) (a b : ℂ) (R : Reciprocal a b (T.erase a) (steiner T)) (S : Set ℂ),
      Indecomposable T ∧ a ∈ T ∧ 3 < T.card ∧ steiner T < rho * mst T ∧
      Embedded R.u R.p R.X R.Y 0 R.n R.E a b (T.erase a) (steiner T) S ∧
      Recipes R S ∧ ¬ HasSurface R := by
  obtain ⟨T,a,b,R,prime,ha,hm,fail,⟨S,tree⟩,absent⟩ := embedded_obstruction h
  have recipes := R.recipes tree (by rwa [insert_erase ha])
  exact ⟨T,a,b,R,S,prime,ha,hm,fail,tree,recipes,fun hs => absent hs.hasCap⟩

end GilbertPollak.Plane
end
end
