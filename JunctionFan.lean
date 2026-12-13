import TraceJunction
import TraceTurns
import MeshCone
import ThreeAngles
import MeshFaces

/-!
The three rows through a trivalent tree junction contribute exactly
the sectors of a full disk fan. Row membership always uses the glued
point, so equal developed positions on other sheets cause no ambiguity.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap

variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}
  (G : Plans R S) {f : ℕ → List ℂ}

private structure RowFan (u : G.Point) (i : ℕ) (a b c : ℂ) : Prop where
  covers : ∀ z, ClosedAngle a b c z →
    ∃ (x : G.Index) (d : Fin 3), G.corner x d = u ∧ G.closedCone x d z
  strict : ∀ (x : G.Index) (d : Fin 3), x.1.val = i → G.corner x d = u →
    ∀ z, G.openCone x d z → InAngle a b c z
  separate : ∀ (x y : G.Index) (d e : Fin 3), x.1.val = i → y.1.val = i →
    G.corner x d = u → G.corner y e = u → ∀ z, G.openCone x d z → G.openCone y e z →
    x = y

/-- In the same row use the triangulated sector. In different rows the
shared bounding ray separates the two open sectors. -/
private theorem combine_fans {u : G.Point} {i k j : ℕ} {a b c d : ℂ}
    (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b)
    (bal : ray b a + ray b c + ray b d = 0)
    (left : G.RowFan u i c b a) (middle : G.RowFan u k d b c)
    (right : G.RowFan u j a b d)
    (rows : ∀ (x : G.Index) (e : Fin 3), G.corner x e = u →
      x.1.val = i ∨ x.1.val = k ∨ x.1.val = j) :
    G.diskFan u := by
  constructor
  · intro z
    rcases three_angles ha hc hd bal z with h | h | h
    · exact left.covers z h
    · exact middle.covers z h
    · exact right.covers z h
  · intro x y e e' hx hy z hz hz'
    have xl h := left.strict x e h hx z hz
    have xm h := middle.strict x e h hx z hz
    have xr h := right.strict x e h hx z hz
    have yl h := left.strict y e' h hy z hz'
    have ym h := middle.strict y e' h hy z hz'
    have yr h := right.strict y e' h hy z hz'
    rcases rows x e hx with h | h | h <;> rcases rows y e' hy with g | g | g
    · exact left.separate x y e e' h g hx hy z hz hz'
    · exact (disjoint_angles (xl h) (ym g)).elim
    · exact (disjoint_angles (yr g) (xl h)).elim
    · exact (disjoint_angles (yl g) (xm h)).elim
    · exact middle.separate x y e e' h g hx hy z hz hz'
    · exact (disjoint_angles (xm h) (yr g)).elim
    · exact (disjoint_angles (xr h) (yl g)).elim
    · exact (disjoint_angles (ym g) (xr h)).elim
    · exact right.separate x y e e' h g hx hy z hz hz'

/-- Only bank occurrences are used in this comparison. In particular
the conclusion need not hold for arbitrary marked copies of a leaf. -/
private theorem same_visit (reg : G.Regular) {i j : ℕ} {u v : G.Point}
    (hu : G.Visit i u) (hv : G.Visit j v) (he : G.seams.pos u = G.seams.pos v) :
    u = v := by
  obtain ⟨_, _, _, hb, hs⟩ := hu
  obtain ⟨_, _, _, hc, ht⟩ := hv
  exact reg.across hs ht hb hc ((G.slot_pos hs).symm.trans (he.trans (G.slot_pos ht)))

/-- Convert a recorded turn into the sector at a prescribed bank point.
Regularity identifies the occurrence in this row with that point. -/
private theorem row_fan (hf : G.Follows f) (reg : G.Regular)
    {u : G.Point} {m i : ℕ} {a b c : ℂ}
    (visit : G.Visit m u) (pos : G.seams.pos u = b)
    (hi : i ≤ R.n) (turn : [a,b,c] <:+: f i) : G.RowFan u i a b c := by
  let row : Fin (R.n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨k, M, hk, hb, hd⟩ := G.slot_of_turn hf (i := row) turn
  obtain ⟨v, hv⟩ := reg.exists_slot row k (hk.trans (G.slot_below row)).le
  have hv' : G.Visit i v := ⟨row, k, rfl, Or.inr hk.le, hv⟩
  have eq : v = u := G.same_visit reg hv' visit
    (((G.slot_pos hv).trans hb).trans pos.symm)
  subst v
  obtain ⟨cover, sep⟩ := G.fan_at_slot reg hk hv hd
  have strict := G.open_at_slot reg hk hv hd
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, d, _, hx, hc⟩ := (cover z).mp hz
    exact ⟨x, d, hx, hc⟩
  · intro x d hx
    exact strict x d (Fin.ext hx)
  · intro x y d e hx hy
    exact sep x y d e (Fin.ext hx) (Fin.ext hy)

/-- At an interior corner, every incident triangle belongs to one of the
three rows through the junction, and their sectors give a complete fan. -/
theorem junction_fan (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    {x : G.Index} {d : Fin 3} (hu : G.inside (G.corner x d)) :
    G.diskFan (G.corner x d) := by
  have slot := G.at_slot x d
  have hk := (G.inside_slot reg slot).mp hu
  have visit : G.Visit x.1.val (G.corner x d) := ⟨x.1, _, rfl, Or.inr hk.le, slot⟩
  have pos := G.slot_pos slot
  obtain ⟨q, r, turn⟩ := G.turn_of_slot hf hk
  obtain ⟨i, k, j, J⟩ := T.junction_of_internal R.hu (Nat.zero_le _)
    (Nat.le_of_lt_succ x.1.isLt) turn
  obtain ⟨a, c, d', ha, hc, hd, ti, tk, tj, bal, _⟩ := J.turns
  have hkj := J.tw.le.trans J.hi
  have hij := J.st.le.trans hkj
  refine G.combine_fans ha hc hd bal
    (G.row_fan hf reg visit pos hij ti)
    (G.row_fan hf reg visit pos hkj tk)
    (G.row_fan hf reg visit pos J.hi tj) ?_
  intro y e he
  have sy := G.at_slot y e
  have hy : G.inside (G.corner y e) := he.symm ▸ hu
  have hky := (G.inside_slot reg sy).mp hy
  have vy : G.Visit y.1.val (G.corner y e) := ⟨y.1, _, rfl, Or.inr hky.le, sy⟩
  have hm := G.visit_member hf vy
  rw [he, pos] at hm
  exact J.only _ (Nat.zero_le _) (Nat.le_of_lt_succ y.1.isLt) hm

/-- A reciprocal triangle determines a single interior point belonging
to all three numbered gaps of the glued disk. -/
theorem triple_point (T : RootTrace R S f) (hf : G.Follows f) (reg : G.Regular)
    (i k j : ℕ) (h : R.E i k) (g : R.E k j) (p : R.E i j) :
    ∃ u, G.inside u ∧ G.gap k u ∧ G.gap i u ∧ G.gap j u := by
  obtain ⟨b, J⟩ := T.junction_of_triangle R.hu h g p
  obtain ⟨a, c, d, _, _, _, ti, tk, tj, _⟩ := J.turns
  have hkj := J.tw.le.trans J.hi
  obtain ⟨u, vu, pu, hu⟩ := G.turn_visit reg hf hkj tk
  obtain ⟨v, vv, pv, _⟩ := G.turn_visit reg hf (J.st.le.trans hkj) ti
  obtain ⟨w, vw, pw, _⟩ := G.turn_visit reg hf J.hi tj
  have ev := G.same_visit reg vv vu (pv.trans pu.symm)
  have ew := G.same_visit reg vw vu (pw.trans pu.symm)
  exact ⟨u, hu, G.visit_gap vu, ev ▸ G.visit_gap vv, ew ▸ G.visit_gap vw⟩

end GilbertPollak.Plane.Plans

#print axioms GilbertPollak.Plane.Plans.junction_fan
#print axioms GilbertPollak.Plane.Plans.triple_point
