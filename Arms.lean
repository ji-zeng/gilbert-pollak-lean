import Fermat
import Full

/-!
Expose one nonzero segment in each branch, even if its first fork is at
the anchor. This allows surgery on a pair of edges of a minimizing
network, and rules out a collapsed edge between two junctions.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane
open Finset
open scoped Classical

variable {a b c d o : ℂ} {A B C D : Finset ℂ} {l m n r : ℝ}

def Link (a : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  ∃ F, Joins (insert a A) F ∧ len F ≤ l

theorem Branch.link (t : Branch a A l) : Link a A l := t.graph
theorem Link.lower (h : Link a A l) : steiner A ≤ l := by
  obtain ⟨G, j, le⟩ := h
  exact (steiner_le (P := A) (F := G) (fun c hc x hx y hy =>
    j c hc _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))).trans le

theorem Link.ins (h : Link a A l) : steiner (insert a A) ≤ l := by
  obtain ⟨_, j, le⟩ := h
  exact (steiner_le j).trans le

theorem Link.empty (a : ℂ) : Link a ∅ 0 :=
  ⟨∅,joins_at.mpr (by simp),by simp [len]⟩

theorem Link.self (a : ℂ) : Link a {a} 0 := by
  simpa [dist_self] using (Branch.tip a a).link

theorem Link.add (p : Link o A l) (q : Link o B r) : Link o (A ∪ B) (l+r) := by
  obtain ⟨F,j,hl⟩ := p
  obtain ⟨G,k,hr⟩ := q
  refine ⟨F ∪ G, joins_at.mpr ?_, (len_union F G).trans (add_le_add hl hr)⟩
  intro χ hχ x hx
  rcases mem_union.mp hx with hx | hx
  · exact joins_at.mp j χ (fun e he => hχ e (mem_union_left _ he)) x hx
  · exact joins_at.mp k χ (fun e he => hχ e (mem_union_right _ he)) x hx

theorem Link.extend (o : ℂ) (p : Link a A l) : Link o A (dist o a + l) := by
  obtain ⟨F,j,hl⟩ := p
  refine ⟨{(o,a)} ∪ F, joins_at.mpr ?_, (len_union _ _).trans ?_⟩
  · intro χ hχ x hx
    have H := joins_at.mp j χ (fun e he => hχ e (mem_union_right _ he)) x hx
    have he : χ o = χ a := hχ (o,a) (mem_union_left _ (mem_singleton_self _))
    exact H.trans he.symm
  · simpa [len] using add_le_add_right hl (dist o a)

def Arm (o a : ℂ) (A : Finset ℂ) (l : ℝ) : Prop :=
  o ≠ a ∧ ∃ P Q x y, A = P ∪ Q ∧ l = dist o a + x + y ∧
    Link a P x ∧ Link o Q y

theorem Arm.link (p : Arm o a A l) : Link o A l := by
  obtain ⟨_,P,Q,x,y,rfl,rfl,h,k⟩ := p
  exact (h.extend o).add k

theorem Arm.make (h : o ≠ a) (p : Link a A l) : Arm o a A (dist o a + l) :=
  ⟨h, A, ∅, l, 0, by simp, by simp, p, Link.empty o⟩

theorem Arm.add (p : Arm o a A l) (q : Link o B r) : Arm o a (A ∪ B) (l+r) := by
  obtain ⟨ha,P,Q,x,y,rfl,rfl,h,k⟩ := p
  exact ⟨ha,P,Q ∪ B,x,y+r,by rw [union_assoc],by ring,h,k.add q⟩

theorem Branch.expose (t : Branch o A l) (ho : o ∉ A) : ∃ a, Arm o a A l := by
  induction t with
  | tip a b =>
    have h : a ≠ b := by simpa using ho
    exact ⟨b,by simpa using Arm.make h (Link.self b)⟩
  | fork a b t s _ ih _ =>
    by_cases h : a = b
    · subst a
      obtain ⟨x,hx⟩ := ih (fun h => ho (mem_union_left _ h))
      exact ⟨x,by simpa using hx.add s.link⟩
    · exact ⟨b,by rw [add_assoc]; exact Arm.make h (t.link.add s.link)⟩

theorem Full.arm (t : Full o a A l) : Arm o a A l := by
  cases t with
  | tip h => simpa using Arm.make h (Link.self _)
  | fork h tl tr _ _ => rw [add_assoc]; exact Arm.make h (tl.branch.link.add tr.branch.link)

theorem Arm.angle (p : Arm o a A l) (q : Arm o b B m) (k : Link o C n)
    (h : l + m + n ≤ steiner (A ∪ B ∪ C)) : ‖ray o a + ray o b‖ ≤ 1 := by
  apply open_angle p.1 q.1
  intro x
  obtain ⟨_,U,V,u,v,rfl,rfl,f,g⟩ := p
  obtain ⟨_,W,Z,w,z,rfl,rfl,i,j⟩ := q
  have H := ((((f.extend x).add (i.extend x)).extend o).add (g.add j) |>.add k).lower
  rw [show U ∪ V ∪ (W ∪ Z) ∪ C = U ∪ W ∪ (V ∪ Z) ∪ C by ac_rfl] at h
  linarith

theorem Arm.balance (p : Arm o a A l) (q : Arm o b B m) (k : Arm o c C n)
    (h : l + m + n ≤ steiner (A ∪ B ∪ C)) :
    ray o a + ray o b + ray o c = 0 := by
  refine three_balance (ray_norm p.1) (ray_norm q.1) (ray_norm k.1)
    (p.angle q k.link h) (p.angle k q.link ?_) (q.angle k p.link ?_)
  all_goals convert h using 1 <;> ac_rfl

theorem Arm.no_four (p : Arm o a A l) (q : Arm o b B m) (k : Arm o c C n)
    (s : Arm o d D r) (h : l + m + n + r ≤ steiner (A ∪ B ∪ C ∪ D)) : False := by
  refine four_impossible (ray_norm p.1) (ray_norm q.1) (ray_norm k.1) (ray_norm s.1)
    (p.angle q (k.link.add s.link) ?_) (p.angle k (q.link.add s.link) ?_)
    (p.angle s (q.link.add k.link) ?_) (q.angle k (p.link.add s.link) ?_)
    (q.angle s (p.link.add k.link) ?_) (k.angle s (p.link.add q.link) ?_)
  all_goals convert h using 1 <;> ac_rfl

end GilbertPollak.Plane
#print axioms GilbertPollak.Plane.Arm.no_four
#print axioms GilbertPollak.Plane.Arm.balance
