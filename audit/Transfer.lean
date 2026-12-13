import audit.Target
import Networks

/-! Transport the minimum tree and the comparison with every network
to the separately elaborated statement in real Cartesian coordinates. -/
set_option autoImplicit false
noncomputable section
namespace GilbertPollakAudit
open Finset Relation GilbertPollak.Plane
open scoped Classical

def pt : Point ≃ ℂ where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

def edge : Point × Point ≃ ℂ × ℂ := Equiv.prodCongr pt pt
def graph (F : Network) : Graph := F.map edge.toEmbedding
def sites (P : Finset Point) : Finset ℂ := P.map pt.toEmbedding

theorem lengths (F : Network) : len (graph F) = length F := by
  unfold len graph length
  rw [sum_map]
  apply sum_congr rfl
  intro e _
  exact Complex.dist_eq_re_im _ _

variable {F : Network} {P : Finset Point}

theorem paths (x y : Point) :
    reachable F x y ↔ LinkedBy (graph F) (pt x) (pt y) := by
  let R := fun u v : Point => (u,v) ∈ F ∨ (v,u) ∈ F
  let S := fun u v : ℂ => (u,v) ∈ graph F ∨ (v,u) ∈ graph F
  have move (u v : Point) : (pt u,pt v) ∈ graph F ↔ (u,v) ∈ F :=
    mem_map' edge.toEmbedding (a := (u,v)) (s := F)
  have back (u v : ℂ) : (u,v) ∈ graph F → (pt.symm u,pt.symm v) ∈ F :=
    (move (pt.symm u) (pt.symm v)).mp
  constructor
  · exact ReflTransGen.lift (r := R) (p := S) pt
      (fun u v h => h.imp (move u v).mpr (move v u).mpr) x y
  · exact ReflTransGen.lift (r := S) (p := R) pt.symm
      (fun u v h => h.imp (back u v) (back v u)) (pt x) (pt y)

theorem spanning : connects P F ↔ Spans (sites P) (graph F) := by
  constructor
  · intro h x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact (paths u v).mp (h u hu v hv)
  · intro h x hx y hy
    exact (paths x y).mpr (h _ (mem_map_of_mem pt.toEmbedding hx) _ (mem_map_of_mem pt.toEmbedding hy))

theorem trees : tree P F ↔ TreeOn (sites P) (graph F) := by
  have inside (e : Point × Point) :
      edge e ∈ sites P ×ˢ sites P ↔ e ∈ P ×ˢ P := by
    rw [mem_product, mem_product]
    exact and_congr (mem_map' pt.toEmbedding) (mem_map' pt.toEmbedding)
  have cut (e : Point × Point) :
      reachable (F.erase e) e.1 e.2 ↔
      LinkedBy ((graph F).erase (edge e)) (edge e).1 (edge e).2 := by
    have eq : graph (F.erase e) = (graph F).erase (edge e) :=
      map_erase edge.toEmbedding F e
    rw [← eq]
    exact paths _ _
  constructor
  · rintro ⟨sub,conn,minimal⟩
    refine ⟨?_,spanning.mp conn,?_⟩
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact (inside e).mpr (sub he)
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact fun h => minimal e he ((cut e).mpr h)
  · rintro ⟨sub,conn,minimal⟩
    exact ⟨fun {e} he => (inside e).mp (sub (mem_map_of_mem edge.toEmbedding he)),spanning.mpr conn,
      fun e he h => minimal _ (mem_map_of_mem edge.toEmbedding he) ((cut e).mp h)⟩

theorem verified : Statement := by
  intro P
  obtain ⟨T,ht,hmin,hbound⟩ := network_comparison (sites P)
  let U := T.map edge.symm.toEmbedding
  have eq : graph U = T := by
    ext e
    exact (mem_map' edge.toEmbedding (a := edge.symm e) (s := U)).trans
      (mem_map' edge.symm.toEmbedding)
  rw [← eq] at ht hmin hbound
  refine ⟨U,trees.mpr ht,?_,?_⟩
  · intro V hv
    rw [← lengths,← lengths V]
    exact hmin _ (trees.mp hv)
  · intro F hf
    rw [← lengths,← lengths F]
    exact hbound _ (spanning.mp hf)

end GilbertPollakAudit
#print axioms GilbertPollakAudit.verified
