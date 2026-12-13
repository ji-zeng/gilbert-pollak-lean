import MeshBase
import MeshDarts
import MeshFaces
import MeshOrder
import SingleSector

/-!
The ordered link at a boundary mark. Each incident triangle supplies a
sector. Concatenating the sectors in the order of the matched sides gives
an angular parameter in the surface, even if its development winds more
than once around the center.
-/
set_option autoImplicit false
noncomputable section
namespace GilbertPollak.Plane.Plans.OrderLink
open Set Filter
open scoped Classical Topology

/-- In the global parameter interval, corner number i occupies one
closed subinterval, with coordinate ranging from zero to one. -/
private def coord (n i : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * t - i

private def band (n i : ℕ) : Set ℝ := coord n i ⁻¹' Icc 0 1

private theorem coord_cont (n i : ℕ) : Continuous (coord n i) := by
  unfold coord
  fun_prop

private theorem band_closed (n i : ℕ) : IsClosed (band n i) :=
  isClosed_Icc.preimage (coord_cont n i)

private theorem coord_lt (n i : ℕ) {t w : ℝ} (htw : t < w) : coord n i t < coord n i w :=
  sub_lt_sub_right (mul_lt_mul_of_pos_left htw (by positivity : 0 < (n : ℝ) + 1)) _

private theorem cover_bands (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i ≤ n, t ∈ band n i := by
  have aux (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hm : s ≤ (m : ℝ) + 1) :
      ∃ i ≤ m, s - i ∈ Icc (0 : ℝ) 1 := by
    induction m with
    | zero => exact ⟨0, le_rfl, by simpa using hs, by simpa using hm⟩
    | succ m ih =>
      by_cases h : s ≤ (m : ℝ) + 1
      · obtain ⟨i, hi, hi'⟩ := ih h
        exact ⟨i, Nat.le_succ_of_le hi, hi'⟩
      · exact ⟨m+1, le_rfl, sub_nonneg.mpr (by push_cast; exact (lt_of_not_ge h).le),
          sub_le_iff_le_add'.mpr hm⟩
  have hp : 0 < (n : ℝ) + 1 := by positivity
  exact aux n (((n : ℝ) + 1) * t) (mul_nonneg hp.le ht.1) (mul_le_of_le_one_right hp.le ht.2)

private theorem band_param {n i : ℕ} (hi : i ≤ n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, coord n i t = a := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨(i + a) / (n + 1 : ℝ), ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1) hp.le,
    (div_le_one hp).mpr (add_le_add (by exact_mod_cast hi) ha.2)⟩, ?_⟩
  rw [coord, mul_div_cancel₀ _ hp.ne', add_sub_cancel_left]

private theorem adjacent {n i j : ℕ} {t : ℝ} (h : i < j)
    (hi : t ∈ band n i) (hj : t ∈ band n j) :
    j = i + 1 ∧ coord n i t = 1 ∧ coord n j t = 0 := by
  have h₁ : coord n i t ≤ 1 := hi.2
  have h₂ : 0 ≤ coord n j t := hj.1
  have h₃ : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold coord at *
  have he : (j : ℝ) = i + 1 := by linarith
  exact ⟨by exact_mod_cast he, by linarith, by linarith⟩

private theorem join_bands (n : ℕ) (v : ℕ → ℝ → ℂ)
    (matchAt : ∀ i < n, v i 1 = v (i+1) 0) :
    ∃ u : ℝ → ℂ, ∀ i ≤ n, ∀ t ∈ band n i, u t = v i (coord n i t) := by
  have order (i j : ℕ) (hj : j ≤ n) (t : ℝ) (hi' : t ∈ band n i) (hj' : t ∈ band n j)
      (hij : i < j) : v i (coord n i t) = v j (coord n j t) := by
    obtain ⟨e, ea, eb⟩ := adjacent hij hi' hj'
    rw [ea, eb, e, matchAt i (hij.trans_le hj)]
  have per (t : ℝ) : ∃ w, ∀ i ≤ n, t ∈ band n i → w = v i (coord n i t) := by
    by_cases h : ∃ j ≤ n, t ∈ band n j
    · obtain ⟨j, hj, hj'⟩ := h
      refine ⟨v j (coord n j t), ?_⟩
      intro i hi hi'
      rcases lt_trichotomy j i with lt | rfl | gt
      · exact order j i hi t hj' hi' lt
      · rfl
      · exact (order i j hj t hi' hj' gt).symm
    · exact ⟨0, fun i hi hi' => (h ⟨i, hi, hi'⟩).elim⟩
  choose u hu using per
  exact ⟨u, fun i hi t ht => hu t i hi ht⟩

private theorem continuous_bands (n : ℕ) {u : ℝ → ℂ}
    (hc : ∀ i ≤ n, ContinuousOn u (band n i)) : ContinuousOn u (Icc 0 1) := by
  let J (i : Fin (n+1)) := band n i.val
  refine ContinuousOn.mono ((locallyFinite_of_finite J).continuousOn_iUnion
    (fun i => band_closed n i.val) (fun i => hc i.val (Nat.le_of_lt_succ i.isLt))) ?_
  intro t ht
  obtain ⟨i, hi, hit⟩ := cover_bands n ht
  exact mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, hit⟩

private theorem orientation_bands (n : ℕ) {u : ℝ → ℂ}
    (turn : ∀ i ≤ n, ∀ t ∈ band n i, ∀ w ∈ band n i, t < w → 0 < wedge (u t) (u w))
    (t : ℝ) :
    ∀ᶠ w in 𝓝 t, w ∈ Ioo (0 : ℝ) 1 →
      (t < w → 0 < wedge (u t) (u w)) ∧ (w < t → wedge (u t) (u w) < 0) := by
  have near : ∀ᶠ w in 𝓝 t, ∀ i ∈ Iic n, w ∈ band n i → t ∈ band n i := by
    refine (eventually_all_finite (finite_Iic n)).mpr ?_
    intro i _
    by_cases hi : t ∈ band n i
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(band_closed n i).isOpen_compl.mem_nhds hi] with w hw
      exact fun he => (hw he).elim
  filter_upwards [near] with w hw
  intro ho
  obtain ⟨i, hi, hi'⟩ := cover_bands n (Ioo_subset_Icc_self ho)
  have ht := hw i hi hi'
  refine ⟨turn i hi t ht w hi', fun h => ?_⟩
  have hh := turn i hi w hi' t ht h
  unfold wedge at *
  linarith

private theorem first_coord (n : ℕ) : coord n 0 0 = 0 := by simp [coord]

private theorem last_coord (n : ℕ) : coord n n 1 = 1 := by simp [coord]

private theorem next_coord (n i : ℕ) (t : ℝ) :
    coord n i t = coord n (i+1) t + 1 := by
  simp only [coord, Nat.cast_add, Nat.cast_one]
  ring

private theorem rotate (i : Fin 3) : i + 2 + 1 = i := by
  revert i
  decide

private theorem rotate' (i : Fin 3) : i + 1 + 2 = i := by
  revert i
  decide

variable {a b : ℂ} {P : Finset ℂ} {l : ℝ} {S : Set ℂ} {R : Reciprocal a b P l}
  {G : Plans R S} {x y : G.Index} {d e : Fin 3} {u : G.Point}

private theorem seam {v w : G.Index} {k j : Fin 3} {z : G.Point}
    (hs : G.Simple) (hp : G.bankPairs) (m : G.Match v w k j) (hz : G.OpenSide v k z) :
    G.inside z ∧ ∀ T, z ∈ G.seams.part T → T = v ∨ T = w := by
  have ho : ¬ G.outside v k := fun he => G.outside_free he w j m
  obtain ⟨r, f, mr, h, g⟩ := G.mate hs hp ho
  rw [h w j m]
  exact ⟨G.open_inside hs hp ho hz, G.paired_indices mr h g hz⟩

variable (L : G.OrderLink x y d e u)

private theorem index_inj (i : ℕ) (hi : i ≤ L.n) (j : ℕ) (hj : j ≤ L.n)
    (he : (L.c i).1 = (L.c j).1) : i = j := by
  have h := L.corner i hi
  rw [he] at h
  exact L.inj i hi j hj (Prod.ext he (G.unique_corner _ (h.trans (L.corner j hj).symm)))

private theorem origin (i : ℕ) (hi : i ≤ L.n) :
    G.site (L.c i).1 (L.c i).2 = G.seams.pos u :=
  congrArg G.seams.pos (L.corner i hi)

private theorem center_mem (i : ℕ) (hi : i ≤ L.n) :
    u ∈ G.seams.part (L.c i).1 := by
  have hm := G.corner_mem (L.c i).1 (L.c i).2
  rwa [L.corner i hi] at hm

/-- Common radius and concatenated direction field of the sectors. -/
private structure Sweep where
  sector : ∀ i, G.SingleSector (L.c i).1 (L.c i).2
  r : ℝ
  pos : 0 < r
  small : ∀ i ≤ L.n, r ≤ (sector i).r
  v : ℝ → ℂ
  along : ∀ i ≤ L.n, ∀ t ∈ band L.n i, v t = (sector i).u (coord L.n i t)

private theorem sweep : Nonempty (Sweep L) := by
  let C (i : ℕ) := Classical.choice (G.single_sector (L.c i).1 (L.c i).2)
  have h : ∀ i < L.n, (C i).u 1 = (C (i+1)).u 0 := by
    intro i hi
    rw [(C i).last, (C (i+1)).first, L.origin i hi.le, L.origin (i+1) hi, (L.step i hi).1]
  obtain ⟨v, hv⟩ := join_bands L.n (fun i => (C i).u) h
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image (Finset.range (L.n+1)) (fun i => (C i).r)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  exact ⟨⟨C, (C j).r, (C j).pos, fun i hi =>
    hmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), v, hv⟩⟩

variable {L}
namespace Sweep
variable (C : Sweep L)

private theorem cont : ContinuousOn C.v (Icc 0 1) := by
  apply continuous_bands L.n
  intro i hi
  exact ((C.sector i).cont.comp (coord_cont L.n i).continuousOn
    (show MapsTo (coord L.n i) (band L.n i) (Icc 0 1) from fun _ ht => ht)).congr (C.along i hi)

private theorem unit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖C.v t‖ = 1 := by
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  rw [C.along i hi t hit]
  exact (C.sector i).unit _ hit

private theorem turn (i : ℕ) (hi : i ≤ L.n) (t : ℝ) (ht : t ∈ band L.n i)
    (w : ℝ) (hw : w ∈ band L.n i) (lt : t < w) : 0 < wedge (C.v t) (C.v w) := by
  rw [C.along i hi t ht, C.along i hi w hw]
  exact (C.sector i).turn _ ht _ hw (coord_lt _ _ lt)

/-- A point on one arc, together with the possible types of that point. -/
private theorem arc {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (i : ℕ) (hi : i ≤ L.n)
    (ht : t ∈ band L.n i) :
    ∃ z ∈ G.seams.part (L.c i).1, G.seams.pos z = G.seams.pos u + s • C.v t ∧
      (coord L.n i t = 0 → G.OpenSide (L.c i).1 (L.c i).2 z) ∧
      (coord L.n i t = 1 → G.OpenSide (L.c i).1 ((L.c i).2+2) z) ∧
      (coord L.n i t ∈ Ioo (0 : ℝ) 1 →
        ∀ j, 0 < Gap.area (G.site (L.c i).1 j) (G.site (L.c i).1 (j+1)) (G.seams.pos z)) := by
  obtain ⟨hz, hf, hl, hh⟩ := (C.sector i).point s ⟨hs.1, hs.2.trans (C.small i hi)⟩
    (coord L.n i t) ht
  rw [← G.tile_image] at hz
  obtain ⟨z, hm, he⟩ := hz
  change G.seams.pos z = _ at he
  refine ⟨z, hm, ?_, ?_, ?_, ?_⟩
  · rw [he, L.origin i hi, C.along i hi t ht]
  · intro h
    refine ⟨hm, ?_⟩
    rw [he]
    exact hf h
  · intro h
    refine ⟨hm, ?_⟩
    rw [rotate, he]
    exact hl h
  · rw [he]
    exact hh

/-- The tile memberships of a positive-radius point remember its
angular parameter up to exactly the overlaps of consecutive bands. -/
private structure Spec (s t : ℝ) (z : G.Point) : Prop where
  pos : G.seams.pos z = G.seams.pos u + s • C.v t
  mem : ∀ i ≤ L.n, t ∈ band L.n i → z ∈ G.seams.part (L.c i).1
  loc : ∀ T, z ∈ G.seams.part T → ∃ j ≤ L.n, t ∈ band L.n j ∧ T = (L.c j).1
  inner : t ∈ Ioo (0 : ℝ) 1 → G.inside z

private theorem point (hs : G.Simple) (hp : G.bankPairs) (hx : G.outside x d)
    (hy : G.outside y e) {s t : ℝ} (hr : s ∈ Ioc 0 C.r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z, C.Spec s t z := by
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  obtain ⟨z, hm, he, hf, hl, hh⟩ := C.arc hr i hi hit
  have together (j : ℕ) (hj : j ≤ L.n) (hjt : t ∈ band L.n j) :
      z ∈ G.seams.part (L.c j).1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨rfl, h₁, _⟩ := adjacent h hit hjt
      exact (G.opposite_side (L.step i hj) (hl h₁)).1
    · exact hm
    · obtain ⟨rfl, _, h₀⟩ := adjacent h hjt hit
      exact (G.opposite_side (G.reverse (L.step j hi)) (hf h₀)).1
  have one (h : ∀ T, z ∈ G.seams.part T → T = (L.c i).1) :
      ∀ T, z ∈ G.seams.part T → ∃ j ≤ L.n, t ∈ band L.n j ∧ T = (L.c j).1 :=
    fun T hT => ⟨i, hi, hit, h T hT⟩
  have two (j : ℕ) (hj : j ≤ L.n) (hjt : t ∈ band L.n j)
      (h : G.inside z ∧ ∀ T, z ∈ G.seams.part T → T = (L.c i).1 ∨ T = (L.c j).1) :
      C.Spec s t z := by
    refine ⟨he, together, ?_, fun _ => h.1⟩
    intro T hT
    rcases h.2 T hT with hi' | hj'
    · exact ⟨i, hi, hit, hi'⟩
    · exact ⟨j, hj, hjt, hj'⟩
  refine ⟨z, ?_⟩
  have hh' : coord L.n i t ∈ Icc (0 : ℝ) 1 := hit
  rcases hh'.1.eq_or_lt with h₀ | h₀
  · have hf' := hf h₀.symm
    cases i with
    | zero =>
      have ho : G.outside (L.c 0).1 (L.c 0).2 := by rw [L.first]; exact hx
      refine ⟨he, together, one (fun _ hw => G.exposed_single ho hf'.1 hf'.2 hw), ?_⟩
      intro ht'
      have lt := coord_lt L.n 0 ht'.1
      rw [first_coord, ← h₀] at lt
      exact (lt_irrefl _ lt).elim
    | succ k =>
      have ha : coord L.n k t = 1 := by rw [next_coord, ← h₀, zero_add]
      have hk : t ∈ band L.n k := by
        change coord L.n k t ∈ Icc (0 : ℝ) 1
        rw [ha]
        exact ⟨zero_le_one, le_rfl⟩
      exact two k (Nat.le_of_succ_le hi) hk (seam hs hp (G.reverse (L.step k hi)) hf')
  rcases hh'.2.eq_or_lt with h₁ | h₁
  · have hl' := hl h₁
    rcases hi.eq_or_lt with rfl | hi'
    · have ho : G.outside (L.c L.n).1 ((L.c L.n).2+2) := by
        rw [L.last]
        exact (rotate' e).symm ▸ hy
      refine ⟨he, together, one (fun _ hw => G.exposed_single ho hl'.1 hl'.2 hw), ?_⟩
      intro ht'
      have lt := coord_lt L.n L.n ht'.2
      rw [last_coord, h₁] at lt
      exact (lt_irrefl _ lt).elim
    · have ha : coord L.n (i+1) t = 0 := by linarith [next_coord L.n i t]
      have hk : t ∈ band L.n (i+1) := by
        change coord L.n (i+1) t ∈ Icc (0 : ℝ) 1
        rw [ha]
        exact ⟨le_rfl, zero_le_one⟩
      exact two _ hi' hk (seam hs hp (L.step i hi') hl')
  obtain ⟨hin, hT⟩ := G.strict_inside hm (hh ⟨h₀, h₁⟩)
  exact ⟨he, together, one hT, fun _ => hin⟩

private structure Lift where
  f : ℝ → ℝ → G.Point
  center : ∀ t, f 0 t = u
  spec : ∀ s ∈ Ioc 0 C.r, ∀ t ∈ Icc (0 : ℝ) 1, C.Spec s t (f s t)

private theorem lift (hs : G.Simple) (hp : G.bankPairs) (hx : G.outside x d)
    (hy : G.outside y e) : Nonempty C.Lift := by
  let f (s t : ℝ) := if h : s ∈ Ioc 0 C.r ∧ t ∈ Icc (0 : ℝ) 1 then
    (C.point hs hp hx hy h.1 h.2).choose else u
  refine ⟨⟨f, fun t => by simp [f], ?_⟩⟩
  intro s hr t ht
  rw [show f s t = (C.point hs hp hx hy hr ht).choose from dite_eq_left ⟨hr, ht⟩]
  exact (C.point hs hp hx hy hr ht).choose_spec

variable {C}
namespace Lift
variable (F : C.Lift)

private theorem first {s : ℝ} (hs : s ∈ Ioc 0 C.r) : G.OpenSide x d (F.f s 0) := by
  have ht : (0 : ℝ) ∈ band L.n 0 := by
    change coord L.n 0 0 ∈ Icc (0 : ℝ) 1
    rw [first_coord]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨z, hm, he, hf, _⟩ := C.arc hs 0 (Nat.zero_le _) ht
  have h := F.spec s hs 0 ⟨le_rfl, zero_le_one⟩
  have eq := G.seams.injective _ (h.mem 0 (Nat.zero_le _) ht) hm (h.pos.trans he.symm)
  have hz := hf (first_coord _)
  rw [L.first, ← eq] at hz
  exact hz

private theorem last {s : ℝ} (hs : s ∈ Ioc 0 C.r) : G.OpenSide y e (F.f s 1) := by
  have ht : (1 : ℝ) ∈ band L.n L.n := by
    change coord L.n L.n 1 ∈ Icc (0 : ℝ) 1
    rw [last_coord]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨z, hm, he, _, hl, _⟩ := C.arc hs L.n le_rfl ht
  have h := F.spec s hs 1 ⟨zero_le_one, le_rfl⟩
  have eq := G.seams.injective _ (h.mem L.n le_rfl ht) hm (h.pos.trans he.symm)
  have hz := hl (last_coord _)
  rw [L.last, ← eq] at hz
  change G.OpenSide y (e+1+2) (F.f s 1) at hz
  rwa [rotate'] at hz

private theorem mem_iff {s t : ℝ} (hs : s ∈ Ioc 0 C.r) (ht : t ∈ Icc (0 : ℝ) 1)
    (i : ℕ) (hi : i ≤ L.n) : F.f s t ∈ G.seams.part (L.c i).1 ↔ t ∈ band L.n i := by
  have h := F.spec s hs t ht
  refine ⟨fun hm => ?_, h.mem i hi⟩
  obtain ⟨j, hj, hjt, he⟩ := h.loc _ hm
  rwa [L.index_inj i hi j hj he]

private theorem closed (s : ℝ) (hs : s ∈ Ioc 0 C.r) (T : Set G.Point)
    (hT : T ∈ G.sheets.tiles) : IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ T} := by
  obtain ⟨w, rfl⟩ := hT
  by_cases hw : ∃ i ≤ L.n, w = (L.c i).1
  · obtain ⟨i, hi, rfl⟩ := hw
    have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ G.seams.part (L.c i).1} =
        Icc 0 1 ∩ band L.n i := by
      ext t
      exact and_congr_right (fun ht => F.mem_iff hs ht i hi)
    rw [he]
    exact isClosed_Icc.inter (band_closed L.n i)
  · have he : {t | t ∈ Icc (0 : ℝ) 1 ∧ F.f s t ∈ G.seams.part w} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht, hm⟩
      obtain ⟨j, hj, _, he⟩ := (F.spec _ hs _ ht).loc w hm
      exact hw ⟨j, hj, he⟩
    rw [he]
    exact isClosed_empty

private theorem simple (s : ℝ) (hs : s ∈ Ioc 0 C.r) : InjOn (F.f s) (Icc 0 1) := by
  intro t ht w hw he
  obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
  have hiw : w ∈ band L.n i := by
    rw [← F.mem_iff hs hw i hi, ← he]
    exact (F.spec _ hs _ ht).mem i hi hit
  have h := (F.spec s hs t ht).pos
  rw [he, (F.spec s hs w hw).pos] at h
  have eq : C.v w = C.v t := smul_right_injective ℂ hs.1.ne' (add_left_cancel h)
  have zero : wedge (C.v t) (C.v t) = 0 := by unfold wedge; ring
  rcases lt_trichotomy t w with hlt | hlt | hlt
  · have hh := C.turn i hi t hit w hiw hlt
    rw [eq, zero] at hh
    exact (lt_irrefl _ hh).elim
  · exact hlt
  · have hh := C.turn i hi w hiw t hit hlt
    rw [eq, zero] at hh
    exact (lt_irrefl _ hh).elim

private theorem covers (hx : G.outside x d) (hy : G.outside y e) :
    G.sheets.Supported u {z | G.inside z → ∃ s ∈ Ioc 0 C.r, ∃ t ∈ Ioo (0 : ℝ) 1,
      F.f s t = z} := by
  refine ⟨C.r, C.pos, ?_⟩
  rintro z ⟨_, ⟨T, rfl⟩, hu, hz⟩ hd hi
  have h0 := L.corner 0 (Nat.zero_le _)
  rw [L.first] at h0
  change G.corner x d = u at h0
  have hu' : ¬ G.inside u := by
    rw [← h0]
    exact fun hn => hn ⟨x, d, hx, G.corner_mem _ _, left_mem_segment ℝ _ _⟩
  have ne : G.seams.pos z ≠ G.seams.pos u := by
    intro he
    have eq := G.seams.injective T hz hu he
    exact hu' (eq ▸ hi)
  have hmem : G.corner x d ∈ G.seams.part T := by rwa [h0]
  obtain ⟨k, hk⟩ := G.corner_transport hmem
  obtain ⟨i, hle, hidx⟩ := L.cover T k (hk.trans h0)
  have hm : z ∈ G.seams.part (L.c i).1 := by rw [hidx]; exact hz
  have ht := G.tri_mem hm
  have hne : G.seams.pos z ≠ G.site (L.c i).1 (L.c i).2 := by rw [L.origin i hle]; exact ne
  have hdist : dist (G.seams.pos z) (G.site (L.c i).1 (L.c i).2) < (C.sector i).r := by
    rw [L.origin i hle]
    exact lt_of_lt_of_le hd (C.small i hle)
  obtain ⟨s, hs, w, hw, he⟩ := (C.sector i).cover _ ht hne hdist
  rw [L.origin i hle] at he
  have len : dist (G.seams.pos z) (G.seams.pos u) = s := by
    rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, (C.sector i).unit _ hw,
      mul_one, Real.norm_eq_abs, abs_of_pos hs.1]
  have hs' : s ∈ Ioc 0 C.r := ⟨hs.1, len.symm.le.trans (le_of_lt hd)⟩
  obtain ⟨t, hct, ht'⟩ := band_param hle hw
  have hit : t ∈ band L.n i := by
    change coord L.n i t ∈ Icc (0 : ℝ) 1
    rwa [ht']
  have H := F.spec s hs' t hct
  have eq : F.f s t = z := by
    apply G.seams.injective _ (H.mem i hle hit) hm
    rw [H.pos, C.along i hle t hit, ht', he]
  have hin : G.inside (F.f s t) := by rwa [eq]
  refine ⟨s, hs', t, ⟨lt_of_le_of_ne hct.1 ?_, lt_of_le_of_ne hct.2 ?_⟩, eq⟩
  · intro h
    rw [← h] at hin
    have hf := F.first hs'
    exact hin ⟨x, d, hx, hf.1, openSegment_subset_segment ℝ _ _ hf.2⟩
  · intro h
    rw [h] at hin
    have hl := F.last hs'
    exact hin ⟨y, e, hy, hl.1, openSegment_subset_segment ℝ _ _ hl.2⟩

end Lift
end Sweep

/-- Every ordered chain of all the corners at a mark gives the full
polar chart from the outgoing side to the incoming side. Simplicity
is checked on the actual sheets, with no bound on the total angle. -/
theorem fan (L : G.OrderLink x y d e u) (hs : G.Simple) (hp : G.bankPairs)
    (hx : G.outside x d) (hy : G.outside y e) :
    Nonempty (G.sheets.FanChart G.inside u {w | G.OpenSide x d w} {w | G.OpenSide y e w}) := by
  obtain ⟨C⟩ := L.sweep
  obtain ⟨F⟩ := C.lift hs hp hx hy
  refine ⟨⟨C.r, C.pos, C.v, fun t ht => C.unit t (Ioo_subset_Icc_self ht), F.f,
    fun t _ => F.center t, ?_, ?_, C.cont, F.closed, F.simple, fun _ hr => F.first hr,
    fun _ hr => F.last hr, fun s hr t ht => (F.spec s hr t (Ioo_subset_Icc_self ht)).inner ht,
    fun t _ => orientation_bands L.n C.turn t, F.covers hx hy⟩⟩
  · intro s hr t ht
    rcases hr.1.eq_or_lt with rfl | h
    · rw [F.center, zero_smul, add_zero]
    · exact (F.spec s ⟨h, hr.2⟩ t ht).pos
  · intro t ht
    obtain ⟨i, hi, hit⟩ := cover_bands L.n ht
    refine ⟨G.seams.part (L.c i).1, mem_range_self _, ?_⟩
    intro s hr
    rcases hr.1.eq_or_lt with rfl | h
    · rw [F.center]
      exact L.center_mem i hi
    · exact (F.spec s ⟨h, hr.2⟩ t ht).mem i hi hit

end GilbertPollak.Plane.Plans.OrderLink

#print axioms GilbertPollak.Plane.Plans.OrderLink.fan
