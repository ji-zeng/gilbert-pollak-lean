import MeshBase
import MeshDarts
import MeshFaces
import SheetsShell

/-!
Assemble a gap from its ear decomposition, in the subtype left after
removing all exterior sides. At a joining step the deleted vertex is
absent from the remaining interval of slots. Consequently the entire
overlap is precisely the retained part of one diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Set Gap
open scoped Classical
variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
variable (G : Plans R S)

private def centerOf (a b c : ℂ) : ℂ :=
  (1/3 : ℝ) • a + (2/3 : ℝ) • ((1/2 : ℝ) • b + (1/2 : ℝ) • c)

private theorem center_pos {p q r : ℂ} (ht : 0 < area p q r) :
    0 < area p q (centerOf p q r) ∧ 0 < area q r (centerOf p q r) ∧
      0 < area r p (centerOf p q r) := by
  have pos := mul_pos (show (0:ℝ) < 1/3 by norm_num) ht
  simp only [centerOf,area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] at pos ⊢
  exact ⟨by convert pos using 1; ring, by convert pos using 1; ring, by convert pos using 1; ring⟩

private theorem center_inside (x : G.Index) : ∃ u ∈ G.seams.part x, G.inside u := by
  have cv : Convex ℝ (G.triangle x) := convex_convexHull ℝ _
  have point (d : Fin 3) : G.site x d ∈ G.triangle x :=
    subset_convexHull ℝ _ (mem_range_self d)
  have mid := cv (point 1) (point 2) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have cen : centerOf (G.site x 0) (G.site x 1) (G.site x 2) ∈ G.triangle x :=
    cv (point 0) mid (by norm_num) (by norm_num) (by norm_num)
  rw [← G.tile_image] at cen
  obtain ⟨u,hu,he⟩ := cen
  refine ⟨u,hu,(G.strict_inside hu ?_).1⟩
  intro d
  have hc := center_pos (G.positive x)
  change G.seams.pos u = _ at he
  rw [he]
  fin_cases d
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

private theorem at_vertex {p q r z : ℂ} (ht : 0 < area p q r)
    (hp : area p q z = 0) (hr : area r p z = 0) : z = p := by
  have hc := coords p q r z
  have hq : 0 < area q r z := by linarith only [ht,hp,hr,Gap.split p q r z]
  simp only [hp,hr,zero_smul,add_zero] at hc
  exact (smul_right_injective ℂ hq.ne' hc).symm

private theorem area_affine (a b p q : ℂ) {s t : ℝ} (h : s+t = 1) :
    area a b (s • p + t • q) = s * area a b p + t * area a b q := by
  rw [show t = 1-s by linarith]
  simp only [area,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- Every supporting line through a convex combination contains each
endpoint of positive weight. At a corner two such lines fix the point. -/
private theorem mix_inside {x : G.Index} {u v w : G.Point}
    (hu : u ∈ G.seams.part x) (hv : v ∈ G.seams.part x) (hw : w ∈ G.seams.part x)
    (hi : G.inside u) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (h : s+t = 1)
    (eq : G.seams.pos w = s • G.seams.pos u + t • G.seams.pos v) : G.inside w := by
  have zero (d : Fin 3) (hz : area (G.site x d) (G.site x (d+1)) (G.seams.pos w) = 0) :
      area (G.site x d) (G.site x (d+1)) (G.seams.pos u) = 0 := by
    rw [eq,area_affine _ _ _ _ h] at hz
    rcases (G.side_support x d (G.tri_mem hu)).eq_or_lt with he|ha
    · exact he.symm
    · exact ((add_pos_of_pos_of_nonneg (mul_pos hs ha)
        (mul_nonneg ht (G.side_support x d (G.tri_mem hv)))).ne' hz).elim
  rintro ⟨y,e,ho,hy,hz⟩
  have corner (f : Fin 3) (he : G.seams.pos w = G.site y f) : False := by
    have eqw : G.corner y f = w := G.seams.injective y (G.corner_mem _ _) hy he.symm
    obtain ⟨d,hd⟩ := G.corner_transport (show G.corner y f ∈ G.seams.part x by rwa [eqw])
    have hw' : G.seams.pos w = G.site x d := congrArg G.seams.pos (hd.trans eqw).symm
    have h₁ := zero d (by rw [hw']; simp [area,wedge])
    have h₂ := zero (d+2) (by
      rw [hw',show d+2+1 = d by fin_cases d <;> rfl]
      exact side_zero (right_mem_segment ℝ _ _))
    rw [show d+2+1 = d by fin_cases d <;> rfl] at h₂
    have huw := G.seams.injective x hu hw ((at_vertex (G.cyclic x d) h₁ h₂).trans hw'.symm)
    exact hi ⟨y,e,ho,by rwa [huw],by rwa [huw]⟩
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with he|he|he
  · exact corner _ he
  · exact corner _ he
  · have xy := G.exposed_single ho hy he hw
    subst y
    have hzero := zero e (side_zero (openSegment_subset_segment ℝ _ _ he))
    exact hi ⟨x,e,ho,hu,G.side_of_zero (G.tri_mem hu) hzero⟩

theorem tile_inside (x : G.Index) :
    (Subtype.val ⁻¹' G.seams.part x : Set {u | G.inside u}).Nonempty ∧
    Convex ℝ ((fun u : {u | G.inside u} => G.sheets.p u) '' (Subtype.val ⁻¹' G.seams.part x)) := by
  obtain ⟨u,hu,hi⟩ := G.center_inside x
  refine ⟨⟨⟨u,hi⟩,hu⟩,?_⟩
  intro p hp q hq s t hs ht h
  rcases hs.eq_or_lt with h0|hs
  · rw [← h0,zero_smul,zero_add,show t = 1 by linarith,one_smul]
    exact hq
  obtain ⟨v,hv,rfl⟩ := hp
  obtain ⟨w,hw,rfl⟩ := hq
  have cv : Convex ℝ (G.sheets.p '' G.seams.part x) :=
    G.sheets.convex _ (mem_range_self x)
  obtain ⟨z,hz,he⟩ := cv (mem_image_of_mem G.sheets.p (show v.val ∈ G.seams.part x from hv))
    (mem_image_of_mem G.sheets.p (show w.val ∈ G.seams.part x from hw)) hs.le ht h
  exact ⟨⟨z,G.mix_inside hv hw hz v.property hs ht h he⟩,hz,he⟩

private def trimmed (x : G.Index) : Set {u | G.inside u} :=
  Subtype.val ⁻¹' G.seams.part x

private def group (k : Fin (R.n+1)) (F : List Face) : Set {u | G.inside u} :=
  {u | ∃ x : G.Index, x.1 = k ∧ G.face x ∈ F ∧ u.val ∈ G.seams.part x}

private structure StackRules : Prop where
  reg : G.Regular
  tile : ∀ x : G.Index, (G.trimmed x).Nonempty ∧
    Convex ℝ ((fun u : {u | G.inside u} => G.sheets.p u) '' G.trimmed x)
  contact : ∀ {x y : G.Index} {u : G.Point}, x ≠ y →
    u ∈ G.seams.part x → u ∈ G.seams.part y →
    (∃ d e, G.corner x d = u ∧ G.corner y e = u) ∨
    ∃ d e, G.OpenSide x d u ∧ G.Match x y d e
  interior : ∀ {x : G.Index} {d : Fin 3} {u : G.Point},
    ¬ G.outside x d → G.OpenSide x d u → G.inside u

variable {k : Fin (R.n+1)} {F : List Face} {q : Face} {i j : ℕ}

private theorem pick_face (hq : q ∈ (G k).faces) :
    ∃ x : G.Index, x.1 = k ∧ G.face x = q := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hq
  exact ⟨⟨k,n⟩, rfl, hn⟩

private theorem group_cons {x : G.Index} (hk : x.1 = k) (hq : G.face x = q) :
    G.group k (q::F) = G.trimmed x ∪ G.group k F := by
  ext u
  constructor
  · rintro ⟨y,hy,hm,hu⟩
    rcases List.mem_cons.mp hm with he|hf
    · have eq := he.trans hq.symm
      have hxy : y = x := G.same_index (d := 0) (e := 0) (hy.trans hk.symm)
        (congrArg Prod.fst eq) (congrArg (fun z : Face => z.2.1) eq)
      subst y
      exact .inl hu
    · exact .inr ⟨y,hy,hf,hu⟩
  · rintro (hu|⟨y,hy,hf,hu⟩)
    · exact ⟨x,hk,List.mem_cons.mpr (.inl hq),hu⟩
    · exact ⟨y,hy,List.mem_cons.mpr (.inr hf),hu⟩

private theorem slot_bounds {p : ℕ → ℂ} (h : Ears p i j F)
    {x : G.Index} (hx : G.face x ∈ F) (e : Fin 3) : i ≤ G.slot x e ∧ G.slot x e ≤ j := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.faces _ hx
  unfold slot
  split_ifs <;> omega

private theorem ear_base {p : ℕ → ℂ} (h : Ears p i j F) :
    ∃ q ∈ F, q.1 = i ∧ q.2.2 = j := by
  cases h <;> exact ⟨_,List.mem_cons_self,rfl,rfl⟩

private theorem match_base {x : G.Index} {d : Fin 3} (hk : x.1 = k)
    (hd : G.slot x d = i) (hd' : G.slot x (d+1) = j) (h : Ears (G k).pos i j F)
    (sub : ∀ q ∈ F, q ∈ (G k).faces) :
    ∃ y : G.Index, y.1 = k ∧ G.face y ∈ F ∧ G.Match x y d 2 := by
  obtain ⟨q,hq,h₁,h₂⟩ := ear_base h
  obtain ⟨y,hy,he⟩ := G.pick_face (sub q hq)
  have eq := hk.trans hy.symm
  have left : G.slot x d = G.slot y (2+1) := by
    change G.slot x d = (G.face y).1
    rw [he,h₁,hd]
  have right : G.slot x (d+1) = G.slot y 2 := by
    change G.slot x (d+1) = (G.face y).2.2
    rw [he,h₂,hd']
  refine ⟨y,hy,by rwa [he],?_,?_,.inl ⟨eq,left,right⟩⟩
  · unfold site
    rw [eq,left]
  · unfold site
    rw [eq,right]

/-- A vertex contact must be one of the two retained slots. At an
open contact both slots must be retained, fixing the whole side. -/
private theorem retained (rules : G.StackRules) {x y : G.Index} {d : Fin 3}
    {u : G.Point} (eq : x.1 = y.1)
    (gone : ∀ e, G.slot x (d+2) ≠ G.slot y e)
    (hx : u ∈ G.seams.part x) (hy : u ∈ G.seams.part y) :
    G.seams.pos u ∈ segment ℝ (G.site x d) (G.site x (d+1)) := by
  have ne : x ≠ y := by
    rintro rfl
    exact gone _ rfl
  rcases rules.contact ne hx hy with ⟨f,e,hf,he⟩ | ⟨f,e,ho,hm⟩
  · have hs : G.slot x f = G.slot y e := rules.reg.unique
      (G.at_slot x f) (show G.Slot x.1 (G.slot y e) (G.corner x f) from
        ⟨y,e,eq.symm,rfl,he.trans hf.symm⟩)
    have tri : ∀ d f : Fin 3, f = d ∨ f = d+1 ∨ f = d+2 := by decide
    rw [← hf,G.corner_pos]
    rcases tri d f with rfl|rfl|rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
    · exact (gone e hs).elim
  · obtain ⟨_,h₁,h₂⟩ := hm.2.2.resolve_right (fun k => k.1 eq)
    have tri : ∀ d f : Fin 3, f = d ∨ f = d+2 ∨ f+1 = d+2 := by decide
    rcases tri d f with he|he|he
    · subst f
      exact openSegment_subset_segment ℝ _ _ ho.2
    · exact (gone _ (he ▸ h₁)).elim
    · exact (gone _ (by rw [← he]; exact h₂)).elim

private theorem join_ear (rules : G.StackRules) {x : G.Index} (d : Fin 3)
    (hk : x.1 = k) (hq : G.face x = q)
    (hd : G.slot x d = i) (hd' : G.slot x (d+1) = j)
    (gone : G.slot x (d+2) < i ∨ j < G.slot x (d+2))
    (h : Ears (G k).pos i j F) (sub : ∀ q ∈ F, q ∈ (G k).faces)
    (tail : G.sheets.Stack G.inside (G.group k F)) :
    G.sheets.Stack G.inside (G.group k (q::F)) := by
  rw [G.group_cons hk hq]
  obtain ⟨y,hy,hy',m⟩ := G.match_base hk hd hd' h sub
  obtain ⟨ne,cv⟩ := rules.tile x
  refine .join (.tile (mem_range_self x) ne cv) tail
    ⟨_,mem_range_self x,fun _ hu => hu.1⟩ ?_ ?_
  · have hz := midpoint_mem_openSegment (𝕜 := ℝ) (G.site x d) (G.site x (d+1))
    obtain ⟨u,⟨hu,hv⟩,he⟩ := G.glued m (openSegment_subset_segment ℝ _ _ hz)
    have ho : G.OpenSide x d u := ⟨hu, by rwa [he]⟩
    have hi := rules.interior (fun out => G.outside_free out y 2 m) ho
    exact ⟨⟨u,hi⟩,hu,y,hy,hy',hv⟩
  · let f := fun u : {u | G.inside u} => G.sheets.p u
    have he : f '' (G.trimmed x ∩ G.group k F) =
        f '' G.trimmed x ∩ segment ℝ (G.site x d) (G.site x (d+1)) := by
      ext z
      constructor
      · rintro ⟨u,⟨hu,w,hw,hw',hv⟩,rfl⟩
        refine ⟨⟨u,hu,rfl⟩,G.retained rules (hk.trans hw.symm) ?_ hu hv⟩
        intro e
        have := G.slot_bounds h hw' e
        omega
      · rintro ⟨⟨u,hu,rfl⟩,hz⟩
        exact ⟨u,⟨hu,y,hy,hy',G.matched_mem m ⟨hu,hz⟩⟩,rfl⟩
    exact he.symm ▸ cv.inter (convex_segment _ _)

private theorem stack_ears (rules : G.StackRules) (h : Ears (G k).pos i j F)
    (sub : ∀ q ∈ F, q ∈ (G k).faces) :
    G.sheets.Stack G.inside (G.group k F) := by
  induction h with
  | triangle i _ =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have empty : G.group k [] = ∅ := by ext; simp [group]
    rw [G.group_cons hx hq,empty,union_empty]
    exact .tile (mem_range_self x) (rules.tile x).1 (rules.tile x).2
  | @low i j F _ rest ih =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have sb : ∀ q ∈ F, q ∈ (G k).faces := fun q hq => sub q (List.mem_cons_of_mem _ hq)
    refine G.join_ear rules 1 hx hq ?_ ?_ ?_ rest sb (ih sb)
    · change (G.face x).2.1 = _
      rw [hq]
    · change (G.face x).2.2 = _
      rw [hq]
    · left
      change (G.face x).1 < i+1
      rw [hq]
      exact Nat.lt_succ_self _
  | @high i j F _ rest ih =>
    obtain ⟨x,hx,hq⟩ := G.pick_face (sub _ List.mem_cons_self)
    have sb : ∀ q ∈ F, q ∈ (G k).faces := fun q hq => sub q (List.mem_cons_of_mem _ hq)
    refine G.join_ear rules 0 hx hq ?_ ?_ ?_ rest sb (ih sb)
    · change (G.face x).1 = _
      rw [hq]
    · change (G.face x).2.1 = _
      rw [hq]
    · right
      change j < (G.face x).2.2
      rw [hq]
      exact Nat.lt_succ_self _

private theorem stack_from_rules (rules : G.StackRules) (i : ℕ) (hi : i ≤ R.n) :
    G.sheets.Stack G.inside {u | G.gap i u.val} := by
  let k : Fin (R.n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have he : {u : {u | G.inside u} | G.gap i u.val} = G.group k (G k).faces := by
    ext u
    constructor
    · rintro ⟨x,hx,hu⟩
      have hk : x.1 = k := Fin.ext hx
      exact ⟨x,hk,by rw [← hk]; exact List.get_mem _ x.2,hu⟩
    · rintro ⟨x,hx,_,hu⟩
      exact ⟨x,congrArg Fin.val hx,hu⟩
  rw [he]
  exact G.stack_ears rules (G k).ears (fun _ h => h)

/-- The interior portion of every numbered gap is a stack of convex
tiles joined successively along nonempty convex portions of diagonals. -/
theorem stack (reg : G.Regular) (hs : G.Simple) (hp : G.bankPairs) (i : ℕ) (hi : i ≤ R.n) :
    G.sheets.Stack G.inside {u | G.gap i u.val} := by
  apply G.stack_from_rules _ i hi
  exact ⟨reg,G.tile_inside,fun ne hx hy => G.contact_cases hs hp ne hx hy,
    fun ho hu => G.open_inside hs hp ho hu⟩

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.tile_inside
#print axioms GilbertPollak.Plane.Plans.stack
