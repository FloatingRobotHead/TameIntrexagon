module
public import VertexInj

/-!
# The closed star as a cone

The vertex coordinate determines the radial parameter. Away from the
vertex, normalizing all other coordinates recovers the opposite point.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

theorem starRay_prod :
    Continuous (fun p : ↥(D.opposite v) × I => D.starRay v p.1.val p.1.property.1 p.2) :=
  D.continuous_starRay v continuous_fst.subtype_val continuous_snd (fun p => p.1.property.1)

theorem starRay_mem (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) :
    D.starRay v x h t ∈ D.closedStar v := by
  obtain ⟨y,hy,sub⟩ := h
  refine ⟨y,hy,?_⟩
  intro i hi
  by_cases e : i = v
  · exact e.symm ▸ hy
  apply sub i
  rw [D.in_star_iff]
  rw [D.in_star_iff,D.starRay_coord,if_neg e,mul_zero,zero_add] at hi
  exact right_ne_zero_of_mul hi

theorem opposite_zero (u : ↥(D.opposite v)) : (D.e.symm u.val).val v = 0 := by
  by_contra n
  exact u.property.2 ((D.in_star_iff u.val v).mpr n)

theorem starRay_height (u : ↥(D.opposite v)) (t : I) :
    (D.e.symm (D.starRay v u.val u.property.1 t)).val v = 1 - t.val := by
  simp [starRay_coord,D.opposite_zero v u]

theorem starRay_in_star (u : ↥(D.opposite v)) (t : I) :
    D.starRay v u.val u.property.1 t ∈ D.star v ↔ t.val < 1 := by
  change 0 < (D.e.symm _).val v ↔ _
  rw [D.starRay_height,sub_pos]

theorem starRay_inj (u w : ↥(D.opposite v)) (s t : I)
    (eq : D.starRay v u.val u.property.1 s = D.starRay v w.val w.property.1 t) :
    s = t ∧ (s ≠ 0 → u = w) := by
  have st : s = t := by
    have ht := congrArg (fun x => (D.e.symm x).val v) eq
    simp only [D.starRay_height] at ht
    exact Subtype.ext (sub_right_injective ht)
  refine ⟨st,?_⟩
  subst t
  intro nz
  have pos : s.val ≠ 0 := fun e => nz (Subtype.ext e)
  apply Subtype.ext
  apply D.e.symm.injective
  ext i
  have hi := congrArg (fun x => (D.e.symm x).val i) eq
  simp only [D.starRay_coord,add_right_inj] at hi
  exact mul_left_cancel₀ pos hi

theorem starRay_exists (ne : Nonempty ↥(D.opposite v)) (x : H.B.X) (h : x ∈ D.closedStar v) :
    ∃ (u : ↥(D.opposite v)) (t : I), D.starRay v u.val u.property.1 t = x := by
  let p := D.e.symm x
  let U (i : D.V) := p.val i - (if i = v then p.val v else 0)
  have nonneg (i) : 0 ≤ U i := by
    by_cases e : i = v
    · simp [U,e]
    simpa [U,e] using D.K.nonneg _ p.property i
  have mass : ∑ i, U i = 1 - p.val v := by
    simp [U,Finset.sum_sub_distrib,D.K.total _ p.property]
  have lower : 0 ≤ 1 - p.val v := mass ▸ Finset.sum_nonneg (fun i _ => nonneg i)
  rcases lower.eq_or_lt with z|pos
  · obtain ⟨u⟩ := ne
    refine ⟨u,0,?_⟩
    rw [starRay_zero]
    apply D.e.symm.injective
    ext i
    rw [starTip_coord]
    change _ = p.val i
    have hi := Finset.single_le_sum (f := U) (fun j _ => nonneg j) (Finset.mem_univ i)
    rw [mass,← z] at hi
    have zero := hi.antisymm (nonneg i)
    by_cases e : i = v
    · rw [if_pos e,e]
      exact (sub_eq_zero.mp z.symm)
    simpa [U,e] using zero.symm
  let t : I := ⟨1 - p.val v,pos.le,sub_le_self _ (D.K.nonneg _ p.property v)⟩
  have nz : t.val ≠ 0 := pos.ne'
  have off (i) (hi : p.val i = 0) : U i / t.val = 0 := by
    by_cases e : i = v
    · simp [U,e]
    simp [U,e,hi]
  let a : ↥D.K.points := ⟨fun i => U i / t.val, by
    refine D.K.face _ p.property _ (fun i => div_nonneg (nonneg i) pos.le) ?_ off
    simp only [div_eq_mul_inv,← Finset.sum_mul,mass]
    exact mul_inv_cancel₀ nz⟩
  have oa : D.e a ∈ D.opposite v := by
    obtain ⟨y,hy,sub⟩ := h
    refine ⟨⟨y,hy,?_⟩,?_⟩
    · intro i hi
      apply sub i
      rw [D.in_star_iff,D.e.symm_apply_apply] at hi
      exact (D.in_star_iff x i).mpr (mt (off i) hi)
    rw [D.in_star_iff,D.e.symm_apply_apply]
    simp [a,U]
  refine ⟨⟨D.e a,oa⟩,t,?_⟩
  apply D.e.symm.injective
  ext i
  rw [D.starRay_coord,D.e.symm_apply_apply]
  change (1 - t.val) * (if i = v then 1 else 0) + t.val * (U i / t.val) = p.val i
  rw [mul_div_cancel₀ _ nz]
  by_cases e : i = v
  · simp [U,e,t]
  simp [U,e]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
