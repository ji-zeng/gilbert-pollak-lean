import TreeLift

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

#print axioms GilbertPollak.Network.rooted_of_separable
