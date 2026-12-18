module

public import PersistentArc
public import SweepThreshold

@[expose] public section

/-!
# Splitting every actual mixed hit at a positive marker

Even an inactive hit has a lift to the turn between the pinned sections.
Outside the fixed gap this lift has a planar neighborhood. Within the
gap the before and after bounds control both possible departures.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t r : ℝ} {m n k : ℕ}

private theorem hit_turn (rev : Bool) (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    let q := orientTime rev (A.clock6 z (if rev then 5 else 2))
    ∃ a b : ℝ, point K rev a ∈ A.I ∧ point K rev b ∈ A.J ∧
      a < q ∧ q < b ∧ b < a + 1 := by
  obtain ⟨hi,_,hj,_⟩ := A.pin.ends _ _ hz
  let u := A.clock6 z
  have first : K.curve (u 0) ∈ A.I := hi
  have last : K.curve (u 3) ∈ A.J := hj
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono u := fit.order
  have len : u 5 < u 0 + 1 := fit.width
  cases rev
  · exact ⟨u 0,u 3,first,last,ord (show (0:Fin 6) < 2 by decide),ord (show (2:Fin 6) < 3 by decide),
      (ord (by decide : (3:Fin 6) < 5)).trans len⟩
  refine ⟨-(u 0 + 1),-(u 3),?_,?_,neg_lt_neg len,
    neg_lt_neg (ord (by decide : (3:Fin 6) < 5)),?_⟩
  · change K.curve (- -(u 0 + 1)) ∈ A.I
    rwa [neg_neg,K.periodic]
  · change K.curve (- -(u 3)) ∈ A.J
    rwa [neg_neg]
  linarith [ord (by decide : (0:Fin 6) < 3)]

/-- The lift includes a neighborhood certificate in the two exterior
cases, so it works for both active and inactive records. -/
theorem FixedArm.place_hit (arm : FixedArm A E rev x y)
    (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    ∃ j : ℤ, let q := orientTime rev (A.clock6 z (if rev then 5 else 2)) + (j:ℝ)
      point K rev q = A.hitPoint rev z ∧
      ((q < x ∧ A.hitPoint rev z ∈ A.I ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0) ∨
       q ∈ Icc x y ∨
       (y < q ∧ A.hitPoint rev z ∈ A.J ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0)) := by
  let v := A.clock6 z (if rev then 5 else 2)
  obtain ⟨a,b,hi,hj,lo,up,len⟩ := hit_turn (A := A) rev z hz
  obtain ⟨j,_,_,front,rear⟩ := arm.enclose hi hj (lo.trans up) len
  let q := orientTime rev v + (j:ℝ)
  have eq : point K rev q = A.hitPoint rev z := by
    unfold point q
    rw [curve_shift,orientTime_twice]
    rfl
  have hq : a + j < q := add_lt_add_left lo _
  have qh : q < b + j := add_lt_add_left up _
  have zero {u : ℝ} (hu : point K rev u ∈ A.P) : height K E rev u = 0 := by
    rw [E.plane] at hu
    exact sub_eq_zero.mpr hu
  refine ⟨j,eq,?_⟩
  rcases lt_or_ge q x with h|h
  · refine Or.inl ⟨h,eq ▸ (show point K rev q ∈ A.I from front q ⟨hq.le,h.le⟩),?_⟩
    filter_upwards [lt_mem_nhds hq,gt_mem_nhds h] with u l u'
      using zero (A.pin.left.on_plane (front u ⟨l.le,u'.le⟩))
  rcases le_or_gt q y with p|p
  · exact Or.inr (Or.inl ⟨h,p⟩)
  refine Or.inr (Or.inr ⟨p,eq ▸ (show point K rev q ∈ A.J from rear q ⟨p.le,qh.le⟩),?_⟩)
  filter_upwards [lt_mem_nhds p,gt_mem_nhds qh] with u l u'
    using zero (A.pin.right.on_plane (rear u ⟨l.le,u'.le⟩))

theorem FixedArm.cover_hits (arm : FixedArm A E rev x y) (m n k : ℕ) :
    A.allHits rev m n k ⊆ A.I ∪ (point K rev '' Icc x y) ∪ A.J := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨j,eq,h|h|h⟩ := arm.place_hit z hz
  · exact Or.inl (Or.inl h.2.1)
  · exact Or.inl (Or.inr ⟨_,h,eq⟩)
  exact Or.inr h.2.1

/-- Both spatial sets are closed after intersecting with the plane.
The only possible overlap inside the gap is the off-plane marker. -/
theorem FixedArm.separate_hits (arm : FixedArm A E rev x y) (hr : r ∈ Ioo x y)
    (pos : 0 < height K E rev r) :
    ∃ g : Space → ℝ, Continuous g ∧ (∀ p, g p ∈ Icc (0:ℝ) 1) ∧
      (∀ p ∈ A.I ∪ point K rev '' Icc x r, p ∈ A.P → g p = 0) ∧
      (∀ p ∈ A.J ∪ point K rev '' Icc r y, p ∈ A.P → g p = 1) := by
  have hp := listed_closed A.pin.listed
  have ci := ((A.pin.left.isClosed hp).union
    (isCompact_Icc (a := x) (b := r) |>.image (point_cont K rev)).isClosed).inter hp
  have cj := ((A.pin.right.isClosed hp).union
    (isCompact_Icc (a := r) (b := y) |>.image (point_cont K rev)).isClosed).inter hp
  have sep : Disjoint ((A.I ∪ point K rev '' Icc x r) ∩ A.P)
      ((A.J ∪ point K rev '' Icc r y) ∩ A.P) := by
    apply disjoint_left.mpr
    rintro p ⟨left,on⟩ ⟨right,_⟩
    rcases left with hi|⟨u,hu,rfl⟩
    · rcases right with hj|⟨v,hv,rfl⟩
      · exact A.pin.left.outside A.pin.right arm.distinct hi hj
      rcases hv.2.eq_or_lt with e|e
      · subst v
        exact A.pin.left.outside A.pin.right arm.distinct hi arm.last
      exact (arm.outside v ⟨hr.1.trans_le hv.1,e⟩).1 hi
    rcases right with hj|⟨v,hv,eq⟩
    · rcases hu.1.eq_or_lt with e|e
      · subst u
        exact A.pin.left.outside A.pin.right arm.distinct arm.first hj
      exact (arm.outside u ⟨e,hu.2.trans_lt hr.2⟩).2 hj
    have e : v = u := arm.injective ⟨hr.1.le.trans hv.1,hv.2⟩ ⟨hu.1,hu.2.trans hr.2.le⟩ eq
    have ur : u = r := le_antisymm hu.2 (hv.1.trans_eq e)
    rw [ur,E.plane] at on
    exact pos.ne' (sub_eq_zero.mpr on)
  obtain ⟨g,lo,hi,bd⟩ := exists_continuous_zero_one_of_isClosed ci cj sep
  exact ⟨g,g.continuous,bd,fun _ h k => lo ⟨h,k⟩,fun _ h k => hi ⟨h,k⟩⟩

private theorem shifted_side (z : (A.test m n k).S) (j : ℤ) {d : ℝ}
    (side : (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d) :
    ∃ᶠ u in 𝓝 (orientTime rev (A.clock6 z (if rev then 5 else 2)) + (j:ℝ)),
      0 < d * height K E rev u := by
  apply (departure_shift K E rev _ j (fun v => 0 < d * v)).mpr
  cases rev <;> exact mem_closure_iff_frequently.mp side

/-- The same positive departure is visible in *every* record hitting
the endpoint, independently of the lift used by its frame. -/
theorem Persistent.positive_side (h : Persistent A E rev x y s t)
    (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)))
    (eq : A.hitPoint rev z = point K rev t) :
    (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 := by
  obtain ⟨j,e,loc⟩ := h.arm.place_hit z hz
  let v := A.clock6 z (if rev then 5 else 2)
  let q := orientTime rev v + (j:ℝ)
  have mid : t ∈ Ioo x y := ⟨h.interior.1.trans_le h.interior.2.1,h.interior.2.2⟩
  have qt : q = t := by
    rcases loc with ⟨_,hi,_⟩|inside|⟨_,hj,_⟩
    · rw [eq] at hi
      exact ((h.arm.outside t mid).1 hi).elim
    · exact h.arm.injective inside (Ioo_subset_Icc_self mid) (e.trans eq)
    rw [eq] at hj
    exact ((h.arm.outside t mid).2 hj).elim
  have dep : ∃ᶠ u in 𝓝 q, 0 < (1:ℝ) * height K E rev u := by
    rw [qt]
    exact h.positive.mono fun _ hu => by simpa only [one_mul] using hu.2
  have freq := (departure_shift K E rev v j (fun w => 0 < (1:ℝ) * w)).mp dep
  have up : Displacement.upAt (fun u => 1 * (E.H (K.curve u) - E.d)) v :=
    mem_closure_iff_frequently.mpr freq
  cases rev <;> exact up

/-- A positive departure in the minus part is restricted to the short
segment. A negative departure in the plus part is impossible. -/
theorem Persistent.split_hit (h : Persistent A E rev x y s t)
    (hr : r ∈ Ioo t y) (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r ∧
      ((A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 →
        A.hitPoint rev z ∈ point K rev '' Icc t r)) ∨
    (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y ∧
      ¬ (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) (-1)) := by
  obtain ⟨j,eq,whereAt⟩ := h.arm.place_hit z hz
  let q := orientTime rev (A.clock6 z (if rev then 5 else 2)) + (j:ℝ)
  have inactive (flat : ∀ᶠ u in 𝓝 q, height K E rev u = 0) {d : ℝ}
      (side : (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d) : False := by
    obtain ⟨u,p,e⟩ := ((shifted_side (A := A) (E := E) (rev := rev) z j side).and_eventually flat).exists
    exact p.ne' (by rw [e,mul_zero])
  rcases whereAt with ⟨_,hi,flat⟩|mid|⟨_,hj,flat⟩
  · exact Or.inl ⟨Or.inl hi,fun side => (inactive flat side).elim⟩
  · have rel := h.arm.gap.relative (t := q) mid
    rcases le_or_gt q r with l|l
    · refine Or.inl ⟨Or.inr ⟨q,⟨mid.1,l⟩,eq⟩,fun side => ⟨q,⟨?_,l⟩,eq⟩⟩
      by_contra! qt
      have up := shifted_side (A := A) (E := E) (rev := rev) z j side
      obtain ⟨u,p,inside,b⟩ := (up.and_eventually (rel.and (gt_mem_nhds qt))).exists
      rw [one_mul] at p
      exact p.not_ge (h.before u ⟨(inside p.ne').1.le,b.le⟩)
    refine Or.inr ⟨Or.inr ⟨q,⟨l.le,mid.2⟩,eq⟩,?_⟩
    intro side
    have sq : s < q := h.interior.2.1.trans_lt (hr.1.trans l)
    have down := shifted_side (A := A) (E := E) (rev := rev) z j side
    obtain ⟨u,p,inside,b⟩ := (down.and_eventually (rel.and (lt_mem_nhds sq))).exists
    have neg := neg_of_mul_pos_right p (by linarith : (-1:ℝ) ≤ 0)
    exact neg.not_ge (h.after u ⟨b.le,(inside neg.ne).2.le⟩)
  exact Or.inr ⟨Or.inl hj,fun side => inactive flat side⟩

end
end Tame.Ray.Box.Mixed
