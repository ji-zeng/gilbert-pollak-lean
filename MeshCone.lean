import ConeDef

/-!
The fan of numbered triangles at an internal vertex of a bank.
The comparison uses list positions throughout, so coincident developed
coordinates elsewhere in the cap do not create extra incidences.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans
open Gap
open scoped Classical
variable {A B : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal A B P l}

/-- In a split fan the strict determinant inequalities on either
side of the cut imply the strict inequalities for the whole angle. -/
private theorem fan_inside {a b c : ℂ} {F : List (ℂ × ℂ × ℂ)} (h : Fan a b c F) :
    ∀ q ∈ F, ∀ x, InAngle q.1 q.2.1 q.2.2 x → InAngle a b c x := by
  induction h with
  | whole _ =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact fun _ hx => hx
  | @cut a b c z F turn inside _ ih =>
    intro q hq x hx
    have det : area a b x * area b c z =
        area a b z * area b c x + area a b c * area z b x := by
      simp only [area,wedge,Complex.sub_re,Complex.sub_im]
      ring
    rcases List.mem_cons.mp hq with rfl | hm
    · have h₁ : 0 < area a b x := hx.1
      have h₂ : 0 < area b z x := hx.2
      rw [Gap.reverse z b x,mul_neg,← sub_eq_add_neg] at det
      refine ⟨h₁,pos_of_mul_pos_right ?_ inside.1.le⟩
      rw [sub_eq_iff_eq_add.mp det.symm]
      exact add_pos (mul_pos h₁ inside.2) (mul_pos turn h₂)
    · obtain ⟨hz,hc⟩ := ih q hm x hx
      refine ⟨pos_of_mul_pos_left ?_ inside.2.le,hc⟩
      rw [det]
      exact add_pos (mul_pos inside.1 hc) (mul_pos turn hz)

private def selectSlot (p : ℕ → ℂ) (k : ℕ) (f : Face) : Option (ℂ × ℂ × ℂ) :=
  if k = f.1 then some (p f.2.2,p f.1,p f.2.1)
  else if k = f.2.1 then some (p f.1,p f.2.1,p f.2.2)
  else if k = f.2.2 then some (p f.2.1,p f.2.2,p f.1)
  else none

private theorem star_as_filter (p : ℕ → ℂ) (k : ℕ) (F : List Face) :
    Gap.star p k F = F.filterMap (selectSlot p k) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨x,y,z⟩ := f
    rw [Gap.star,List.filterMap_cons,ih]
    simp only [selectSlot]
    split_ifs <;> rfl

variable (G : Plans R S)

private def angleTriple (x : G.Index) (d : Fin 3) : ℂ × ℂ × ℂ :=
  (G.site x (d+2),G.site x d,G.site x (d+1))

private theorem select_iff (x : G.Index) (k : ℕ) (q : ℂ × ℂ × ℂ) :
    selectSlot (G x.1).pos k (G.face x) = some q ↔
      ∃ d, G.slot x d = k ∧ G.angleTriple x d = q := by
  obtain ⟨_,h₁,h₂,_⟩ := (G x.1).triangles (G.face x) (List.get_mem _ x.2)
  constructor
  · unfold selectSlot
    split
    · next hk => exact fun h => ⟨0,hk.symm,Option.some.inj h⟩
    split
    · next hk => exact fun h => ⟨1,hk.symm,Option.some.inj h⟩
    split
    · next hk => exact fun h => ⟨2,hk.symm,Option.some.inj h⟩
    · simp
  · rintro ⟨d,rfl,rfl⟩
    let f := G.face x
    let p := (G x.1).pos
    fin_cases d
    · change selectSlot p f.1 f = some (p f.2.2,p f.1,p f.2.1)
      rw [selectSlot,ite_eq_left rfl]
    · change selectSlot p f.2.1 f = some (p f.1,p f.2.1,p f.2.2)
      rw [selectSlot,ite_eq_right h₁.ne',ite_eq_left rfl]
    · change selectSlot p f.2.2 f = some (p f.2.1,p f.2.2,p f.1)
      rw [selectSlot,ite_eq_right (h₁.trans h₂).ne',ite_eq_right h₂.ne',ite_eq_left rfl]

variable (reg : G.Regular) {i : Fin (R.n + 1)} {k : ℕ} {u : G.Point}

include reg in
private theorem select_corner (hu : G.Slot i k u) (j : Fin (G i).faces.length) (d : Fin 3)
    (hc : G.corner ⟨i,j⟩ d = u) :
    selectSlot (G i).pos k ((G i).faces.get j) = some (G.angleTriple ⟨i,j⟩ d) := by
  apply (G.select_iff ⟨i,j⟩ k _).mpr
  exact ⟨d,reg.unique ⟨⟨i,j⟩,d,rfl,rfl,hc⟩ hu,rfl⟩

include reg in
private theorem sectors_of_slot (hu : G.Slot i k u) (q : ℂ × ℂ × ℂ) :
    q ∈ Gap.star (G i).pos k (G i).faces ↔
      ∃ (x : G.Index) (d : Fin 3), x.1 = i ∧ G.corner x d = u ∧ G.angleTriple x d = q := by
  rw [star_as_filter,List.mem_filterMap]
  constructor
  · rintro ⟨f,hf,hq⟩
    obtain ⟨j,rfl⟩ := List.get_of_mem hf
    obtain ⟨d,hd,he⟩ := (G.select_iff ⟨i,j⟩ k q).mp hq
    exact ⟨⟨i,j⟩,d,rfl,reg.agree ⟨⟨i,j⟩,d,rfl,hd,rfl⟩ hu,he⟩
  · rintro ⟨⟨i',j⟩,d,hi,hc,rfl⟩
    change i' = i at hi
    subst i'
    exact ⟨_,List.get_mem _ j,G.select_corner reg hu j d hc⟩

variable {a b c : ℂ} {M : List ℂ}

include reg in
theorem fan_at_slot (hk : k < (G i).C.inner.length) (hu : G.Slot i k u)
    (slot : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k = a::b::c::M) :
    (∀ z, ClosedAngle a b c z ↔ ∃ (x : G.Index) (d : Fin 3),
      x.1 = i ∧ G.corner x d = u ∧ G.closedCone x d z) ∧
    (∀ (x y : G.Index) (d e : Fin 3), x.1 = i → y.1 = i →
      G.corner x d = u → G.corner y e = u → ∀ z, G.openCone x d z → G.openCone y e z →
      x = y) := by
  have fan := (G i).bank_fan k hk slot
  constructor
  · intro z
    rw [fan.covers]
    constructor
    · rintro ⟨q,hq,hz⟩
      obtain ⟨x,d,hi,hc,rfl⟩ := (G.sectors_of_slot reg hu q).mp hq
      exact ⟨x,d,hi,hc,hz⟩
    · rintro ⟨x,d,hi,hc,hz⟩
      exact ⟨G.angleTriple x d,(G.sectors_of_slot reg hu _).mpr ⟨x,d,hi,hc,rfl⟩,hz⟩
  · rintro ⟨i₁,j⟩ ⟨i₂,m⟩ d e h₁ h₂ hc hc' z hz hz'
    change i₁ = i at h₁
    change i₂ = i at h₂
    subst i₁
    subst i₂
    have dis := fan.disjoint
    rw [star_as_filter,List.pairwise_filterMap,List.pairwise_iff_get] at dis
    have hj := G.select_corner reg hu j d hc
    have hm := G.select_corner reg hu m e hc'
    rcases lt_trichotomy j m with hlt | he | hlt
    · exact (dis j m hlt _ hj _ hm z hz hz').elim
    · rw [he]
    · exact (dis m j hlt _ hm _ hj z hz' hz).elim

include reg in
theorem open_at_slot (hk : k < (G i).C.inner.length) (hu : G.Slot i k u)
    (slot : (R.p (Network.nextMark R.n i)::(G i).C.first::(G i).C.inner).drop k = a::b::c::M) :
    ∀ (x : G.Index) (d : Fin 3), x.1 = i → G.corner x d = u →
      ∀ z, G.openCone x d z → InAngle a b c z := by
  intro x d hi hc z hz
  exact fan_inside ((G i).bank_fan k hk slot) (G.angleTriple x d)
    ((G.sectors_of_slot reg hu _).mpr ⟨x,d,hi,hc,rfl⟩) z hz

end GilbertPollak.Plane.Plans
#print axioms GilbertPollak.Plane.Plans.fan_at_slot
#print axioms GilbertPollak.Plane.Plans.open_at_slot
