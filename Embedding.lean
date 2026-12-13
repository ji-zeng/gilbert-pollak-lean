import Mathlib.Tactic.Abel
import Reciprocal
import Arms
import Attainment
import Mathlib.Analysis.Convex.Segment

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
#print axioms GilbertPollak.Plane.Embedded.save
#print axioms GilbertPollak.Plane.Layout.embedded
#print axioms GilbertPollak.Plane.Reciprocal.embedded_minimum
