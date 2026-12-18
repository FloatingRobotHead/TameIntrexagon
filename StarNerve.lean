module

public import StarTower

/-!
# The closed patch nerve of the top level

Enlarge the lifted patches to an open cover with the same finite intersections
and connected members. A point of the cover moves within one of its original
patches to the barycenter of its support. This puts it simultaneously in all
the original patches whose enlargements contained it. Consequently every
two-element-valued cocycle of the closed patch nerve is exact at termination.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower Terminal
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- A point belongs to the enlargement if the label is positive there and
every lifted patch through the point meets the original lifted patch. -/
def enlarged (r : Projection L.stage B) (i : Fin n) : Set B.X :=
  {p | 0 < (r.q p).val (L.v i) ∧ ∀ j, p ∈ L.piece B j → (L.piece B i ∩ L.piece B j).Nonempty}

theorem enlarged_open (r : Projection L.stage B) (i : Fin n) : IsOpen (L.enlarged r i) := by
  let bad := {j // ¬ (L.piece B i ∩ L.piece B j).Nonempty}
  let C := ⋃ j : bad, L.piece B j.val
  have cl : IsClosed C := isClosed_iUnion_of_finite fun j => (L.piece_compact B j.val).isClosed
  have eq : L.enlarged r i = {p | 0 < (r.q p).val (L.v i)} ∩ Cᶜ := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨hp,fun h' => ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp h'
      exact j.property (h _ hj)
    rintro ⟨hp,h⟩
    refine ⟨hp,fun j hj => ?_⟩
    by_contra hm
    exact h (mem_iUnion.mpr ⟨⟨j,hm⟩,hj⟩)
  rw [eq]
  exact (isOpen_lt continuous_const ((continuous_apply _).comp
    r.cont.subtype_val)).inter cl.isOpen_compl

theorem projected (r : Projection L.stage B) {p : B.X} {i : Fin n}
    (hp : p ∈ L.piece B i) : r.q p ∈ L.patch i := by
  rw [← L.piece_target r i]
  exact ⟨p,hp,rfl⟩

theorem piece_sub (r : Projection L.stage B) (i : Fin n) : L.piece B i ⊆ L.enlarged r i := by
  intro p hp
  exact ⟨L.pos.trans_le (L.projected r hp),fun _ h => ⟨p,hp,h⟩⟩

theorem mem_piece_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (h : (L.piece B i ∩ L.piece B j).Nonempty)
    {p : B.X} (hp : p ∈ L.piece B j) (hpi : r.q p ∈ L.patch i) : p ∈ L.piece B i := by
  rw [← L.piece_target r i] at hpi
  obtain ⟨q,hq,hqp⟩ := hpi
  exact (L.coincide_of_meet tr r h hq hp hqp) ▸ hq

theorem bw_center (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (x : ↥K.points) :
    ∃ y : ↥K.points, (∀ v, x.val v = 0 → y.val v = 0) ∧
      ∀ v, 0 < x.val v → a < y.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact dim _ x.property
  have ne : S.Nonempty := by
    by_contra h
    have hz (v) : x.val v = 0 := by
      by_contra hv
      exact h ⟨v,by simp [S,hv]⟩
    have total := K.total _ x.property
    simp [hz] at total
  have pos : (0:ℝ) < S.card := by exact_mod_cast ne.card_pos
  let y := fun v => if v ∈ S then (1 / S.card : ℝ) else 0
  have sub (v) (h : x.val v = 0) : y v = 0 := by simp [y,S,h]
  have mem : y ∈ K.points := by
    apply K.face _ x.property y _ _ sub
    · intro v
      unfold y
      split <;> positivity
    simp only [y,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  refine ⟨⟨y,mem⟩,sub,fun v hv => ?_⟩
  change a < y v
  rw [show y v = (1/S.card:ℝ) by simp [y,S,hv.ne']]
  exact small.trans_le (one_div_le_one_div_of_le pos (by exact_mod_cast count))

/-- One original patch at the starting point suffices for the whole motion.
The endpoint witnesses every simultaneous overlap. -/
theorem enlarged_center (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (p : B.X) :
    ∃ (j : Fin n) (q : B.X), p ∈ L.piece B j ∧ q ∈ L.piece B j ∧
      (∀ v, (r.q p).val v = 0 → (r.q q).val v = 0) ∧
      ∀ i, p ∈ L.enlarged r i → q ∈ L.piece B i := by
  obtain ⟨j,hj⟩ := L.piece_cover full p
  obtain ⟨y,sub,big⟩ := bw_center small dim (r.q p)
  have mem : y ∈ L.patch j := (big _ (L.piece_sub r j hj).1).le
  rw [← L.piece_target r j] at mem
  obtain ⟨q,hq,eq⟩ := mem
  subst y
  exact ⟨j,q,hj,hq,sub,fun i hi => L.mem_piece_of_meet tr r (hi.2 j hj) hq (big _ hi.1).le⟩


theorem line_max {x y : ↥K.points} (sub : ∀ v, x.val v = 0 → y.val v = 0)
    (t : I) (u : V) : (line x y sub t).val u ≤ max (x.val u) (y.val u) := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left (x.val u) (y.val u)) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left (le_max_right (x.val u) (y.val u)) t.property.1)
  rw [← add_mul,sub_add_cancel,one_mul] at h
  exact h

/-- Along a lifted straight segment, any other patch encountered
already contains one of the endpoints. -/
theorem enlarged_segment (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} {p q : B.X}
    (hp : p ∈ L.piece B j) (hq : q ∈ L.piece B j)
    (ep : p ∈ L.enlarged r i) (eq : q ∈ L.enlarged r i)
    (sub : ∀ v, (r.q p).val v = 0 → (r.q q).val v = 0) :
    ∃ S ⊆ L.enlarged r i, p ∈ S ∧ q ∈ S ∧ IsPreconnected S := by
  obtain ⟨z,hz⟩ := L.nonempty j
  let f := line (r.q p) (r.q q) sub
  have cf : Continuous f := continuous_line continuous_const continuous_const
    continuous_id (fun _ => sub)
  have mem (t : I) : f t ∈ L.patch j :=
    L.line_mem sub (L.projected r hp) (L.projected r hq) t
  let d (t : I) : L.block := ⟨(z,f t),mem_iUnion.mpr ⟨j,hz,mem t⟩⟩
  let g := B.f ∘ d
  have cg : Continuous g := B.cf.comp ((continuous_const.prodMk cf).subtype_mk _)
  have gmem (t : I) : g t ∈ L.piece B j := ⟨d t,⟨hz,mem t⟩,rfl⟩
  have pr (t : I) : r.q (g t) = f t := r.proj (d t)
  have inj : InjOn r.q (L.piece B j) := fun u hu _ hv =>
    L.coincide_of_meet tr r ⟨u,hu,hu⟩ hu hv
  refine ⟨range g,?_,⟨0,inj (gmem 0) hp ((pr 0).trans (line_zero _ _ sub))⟩,
    ⟨1,inj (gmem 1) hq ((pr 1).trans (line_one _ _ sub))⟩,isPreconnected_range cg⟩
  rintro _ ⟨t,rfl⟩
  constructor
  · rw [pr]
    have le := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left ((r.q p).val (L.v i)) ((r.q q).val (L.v i)))
        (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (min_le_right ((r.q p).val (L.v i)) ((r.q q).val (L.v i)))
        t.property.1)
    rw [← add_mul,sub_add_cancel,one_mul] at le
    exact (lt_min ep.1 eq.1).trans_le le
  intro k hk
  have hit : (L.piece B k ∩ L.piece B j).Nonempty := ⟨g t,hk,gmem t⟩
  have le : a ≤ (r.q (g t)).val (L.v k) := L.projected r hk
  rw [pr] at le
  rcases le_max_iff.mp (le.trans (line_max sub t (L.v k))) with h|h
  · exact ep.2 k (L.mem_piece_of_meet tr r hit hp h)
  exact eq.2 k (L.mem_piece_of_meet tr r hit hq h)

theorem piece_preconnected (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (i : Fin n) : IsPreconnected (L.piece B i) := by
  have h := L.inter_preconnected i i
  rw [Set.inter_self] at h
  obtain ⟨e,_,_⟩ := L.piece_homeomorph tr r i
  letI := isPreconnected_iff_preconnectedSpace.mp h
  have eq : range (fun y => (e y).val) = L.piece B i := by
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      exact (e y).property
    intro hp
    exact ⟨e.symm ⟨p,hp⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact eq ▸ isPreconnected_range e.continuous.subtype_val

theorem enlarged_preconnected (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (i : Fin n) :
    IsPreconnected (L.enlarged r i) := by
  obtain ⟨x,hx⟩ := (L.cell_nonempty i).image B.f
  apply isPreconnected_of_forall x
  intro p hp
  obtain ⟨j,q,pj,qj,sub,hq⟩ := L.enlarged_center full tr r small dim p
  have qi := hq i hp
  obtain ⟨S,ss,ps,qs,cs⟩ := L.enlarged_segment tr r pj qj hp (L.piece_sub r i qi) sub
  exact ⟨L.piece B i ∪ S,union_subset (L.piece_sub r i) ss,Or.inl hx,Or.inr ps,
    (L.piece_preconnected tr r i).union q qi qs cs⟩

/-- The open enlargements have exactly the original nerve. -/
theorem enlarged_nerve (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (s : Set (Fin n)) :
    (∃ p, ∀ i ∈ s, p ∈ L.enlarged r i) ↔ ∃ p, ∀ i ∈ s, p ∈ L.piece B i := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨_,q,_,_,_,hq⟩ := L.enlarged_center full tr r small dim p
    exact ⟨q,fun i hi => hq i (hp i hi)⟩
  rintro ⟨p,hp⟩
  exact ⟨p,fun i hi => L.piece_sub r i (hp i hi)⟩

variable {L}

/-- Every cocycle of transition bits on the closed lifted patches
is the coboundary of a label on each patch. -/
theorem Last.coversExact (last : L.Last B m) (cf : Continuous f) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    Terminal.CoversExact (L.piece B) := by
  letI : ConnectedSpace B.X := last.connected cf
  obtain ⟨r,_⟩ := last.projection
  intro k diag cycle
  have cover (x : B.X) : ∃ i, x ∈ L.enlarged r i := by
    obtain ⟨i,hi⟩ := L.piece_cover last.full x
    exact ⟨i,L.piece_sub r i hi⟩
  have cycle' (i j l) (h : (L.enlarged r i ∩ L.enlarged r j ∩ L.enlarged r l).Nonempty) :
      k i j + k j l = k i l := by
    obtain ⟨p,⟨pi,pj⟩,pl⟩ := h
    obtain ⟨_,q,_,_,_,hq⟩ := L.enlarged_center last.full last.tracks r small dim p
    exact cycle i j l ⟨q,⟨hq i pi,hq j pj⟩,hq l pl⟩
  obtain ⟨b,hb⟩ := exact_of_no_two _ (L.enlarged_open r)
    (L.enlarged_preconnected last.full last.tracks r small dim) cover k diag cycle' last.terminal.1
  refine ⟨b,fun i j h => hb i j ?_⟩
  obtain ⟨p,pi,pj⟩ := h
  exact ⟨p,L.piece_sub r i pi,L.piece_sub r j pj⟩

end
end WeakSakuma.StarGraph
end
