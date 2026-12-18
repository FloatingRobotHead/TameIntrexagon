module
public import DiskEdges

/-!
# A pair of incident triangles gives an open patch

Use one barycentric coordinate and the signed difference of the
opposite coordinates as local parameters. In these coordinates the
common edge is a horizontal interval.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex.DiskEdge
open Set Topology Function Filter
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}
    {i j a b : V}

def patchDomain : Set P := {p | 0 < p.1 ∧ 0 < 1 - p.1 - max p.2 0 - max (-p.2) 0}

def place (i j a b : V) (p : P) (k : V) : ℝ :=
  (if k = i then p.1 else 0) +
  (if k = j then 1 - p.1 - max p.2 0 - max (-p.2) 0 else 0) +
  (if k = a then max p.2 0 else 0) + (if k = b then max (-p.2) 0 else 0)

omit [Fintype V] in
theorem place_cont (i j a b : V) : Continuous (place i j a b) := by
  apply continuous_pi
  intro k
  unfold place
  split_ifs <;> fun_prop

theorem place_mem (ha : a ∈ wings K i j) (hb : b ∈ wings K i j) {p : P} (hp : p ∈ patchDomain) :
    place i j a b p ∈ K.points := by
  have witness : ∃ y : ↥K.points, ∀ k, y.val k = 0 → place i j a b p k = 0 := by
    rcases le_total 0 p.2 with h|h
    · obtain ⟨y,hi,hj,hk⟩ := ha.2.2
      refine ⟨y,fun k e => ?_⟩
      simp [place,show k ≠ i from fun r => hi (r ▸ e),show k ≠ j from fun r => hj (r ▸ e),
        show k ≠ a from fun r => hk (r ▸ e),max_eq_right (neg_nonpos.mpr h)]
    obtain ⟨y,hi,hj,hk⟩ := hb.2.2
    refine ⟨y,fun k e => ?_⟩
    simp [place,show k ≠ i from fun r => hi (r ▸ e),show k ≠ j from fun r => hj (r ▸ e),
      show k ≠ b from fun r => hk (r ▸ e),max_eq_right h]
  obtain ⟨y,off⟩ := witness
  refine K.face _ y.property _ ?_ ?_ off
  · intro k
    unfold place
    apply add_nonneg
    · apply add_nonneg
      · exact add_nonneg (ite_nonneg hp.1.le le_rfl) (ite_nonneg hp.2.le le_rfl)
      · exact ite_nonneg (le_max_right _ _) le_rfl
    · exact ite_nonneg (le_max_right _ _) le_rfl
  · simp [place, Finset.sum_add_distrib]
    ring

theorem place_inj (ij : i ≠ j) (ha : a ∈ wings K i j) (hb : b ∈ wings K i j)
    (ab : a ≠ b) : Injective (place i j a b) := by
  have p1 (p : P) : place i j a b p i = p.1 := by simp [place,ij,ha.1.symm,hb.1.symm]
  have p2 (p : P) : place i j a b p a - place i j a b p b = p.2 := by
    simp only [place,if_neg ha.1,if_neg ha.2.1,if_neg hb.1,if_neg hb.2.1,
      if_neg ab,if_neg ab.symm,if_true,add_zero,zero_add]
    rcases le_total 0 p.2 with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  intro p q eq
  apply Prod.ext
  · rw [← p1 p,← p1 q,eq]
  rw [← p2 p,← p2 q,eq]

theorem hit_wing {x : ↥K.points} {U : Set ↥K.points} (near : U ∈ 𝓝 x)
    (h : ∀ k, x.val k ≠ 0 ↔ k = i ∨ k = j) (ha : a ∈ wings K i j) :
    ∃ z ∈ U, z.val a ≠ 0 := by
  obtain ⟨y,hi,hj,hk⟩ := ha.2.2
  let f := fun t : ℝ => (1 - t) • x.val + t • y.val
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨B,nb,into⟩ := (mem_nhds_subtype _ _ _).mp near
  have near' : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ B :=
    c.continuousWithinAt (by simpa [f] using nb)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have lt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,pos,small⟩ := (near'.and (lo.and lt)).exists
  have nn (k) := mul_nonneg (sub_nonneg.mpr small.le) (K.nonneg _ x.property k)
  have mem : f t ∈ K.points := by
    apply K.face _ y.property
    · intro k
      exact add_nonneg (nn k) (mul_nonneg pos.le (K.nonneg _ y.property k))
    · simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,K.total _ x.property,K.total _ y.property,mul_one,sub_add_cancel]
    intro k off
    have off' : x.val k = 0 := by_contra fun nz =>
      ((h k).mp nz).elim (fun eq => hi (eq ▸ off)) (fun eq => hj (eq ▸ off))
    simp [f,off,off']
  exact ⟨⟨f t,mem⟩,into ht,(add_pos_of_nonneg_of_pos (nn a)
    (mul_pos pos (lt_of_le_of_ne (K.nonneg _ y.property a) hk.symm))).ne'⟩

theorem count (coord : StandardDisk ≃ₜ ↥K.points) (op : PlaneRule)
    (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1)
    (ij : i ≠ j) (h : ∀ k, x.val k ≠ 0 ↔ k = i ∨ k = j) :
    (wings K i j).ncard = 2 := by
  obtain ⟨a,ha,b,hb,ab⟩ := two_wings coord op x hx i j ij h
  have sum : x.val i + x.val j = 1 := by
    rw [← Fintype.sum_eq_add i j ij (fun k hk => by_contra fun hn =>
      ((h k).mp hn).elim hk.1 hk.2)]
    exact K.total _ x.property
  have hp : (x.val i,0) ∈ patchDomain := by
    refine ⟨lt_of_le_of_ne (K.nonneg _ x.property i) ((h i).mpr (.inl rfl)).symm,?_⟩
    have hj := lt_of_le_of_ne (K.nonneg _ x.property j) ((h j).mpr (.inr rfl)).symm
    simp only [neg_zero,max_self,sub_zero]
    linarith
  have opened : IsOpen patchDomain := by
    have c : Continuous (fun p : P => 1 - p.1 - max p.2 0 - max (-p.2) 0) := by fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const c)
  let f (p : ↥patchDomain) : ↥K.points :=
    ⟨place i j a b p.val,place_mem ha hb p.property⟩
  have cf : Continuous f := ((place_cont i j a b).comp continuous_subtype_val).subtype_mk _
  have inj : Injective f :=
    fun _ _ eq => Subtype.ext (place_inj ij ha hb ab (congrArg Subtype.val eq))
  have center : f ⟨(x.val i,0),hp⟩ = x := by
    apply Subtype.ext
    funext k
    change place i j a b (x.val i,0) k = _
    by_cases hi : k = i
    · subst k
      simp [place,ij]
    by_cases hj : k = j
    · subst k
      simp [place,hi]
      linarith
    have off : x.val k = 0 := by_contra fun nz => ((h k).mp nz).elim hi hj
    simp [place,hi,hj,off]
  have near := disk_patch coord op (opened.mem_nhds hp) f cf inj
  rw [center] at near
  refine Set.ncard_eq_two.mpr ⟨a,b,ab,Set.ext fun k => ?_⟩
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hk
    obtain ⟨_,⟨p,rfl⟩,act⟩ := hit_wing near h hk
    by_contra! n
    exact act (by simp [f,place,hk.1,hk.2.1,n.1,n.2])
  rintro (rfl | rfl)
  · exact ha
  exact hb

end
end WeakSakuma.Tower.Complex.DiskEdge
end
