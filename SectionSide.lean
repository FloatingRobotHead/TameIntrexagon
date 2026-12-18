module

public import ArrayEnds

@[expose] public section

/-!
# A connected plane section leaves the curve on one side

Cut a period at a point off the plane. A point on the opposite side
would be bracketed by two contacts. Their common section component
lifts to an interval, which must then contain one of the two off-plane
points.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

theorem section_side {K : Knot} {P : Set Space} (E : PlaneEquation P)
    (conn : IsPreconnected (range K.curve ∩ P)) (x : ℝ) (off : K.curve x ∉ P) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d) := by
  let a := E.H (K.curve x) - E.d
  have nz : a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply off
    rw [E.plane]
    exact h
  let f (s : ℝ) := a * (E.H (K.curve s) - E.d)
  have cont : Continuous f := continuous_const.mul
    ((E.H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const)
  have zero (t : ℝ) : f t = 0 ↔ K.curve t ∈ P := by
    rw [E.plane]
    simp only [f,mul_eq_zero,nz,false_or,sub_eq_zero,mem_setOf_eq]
  have pos : 0 < f x := mul_self_pos.mpr nz
  have endpos : 0 < f (x + 1) := by simpa only [f,K.periodic x] using pos
  have closed : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  refine ⟨a,nz,fun s => ?_⟩
  let y := s - (⌊s-x⌋ : ℝ)
  have eq : K.curve y = K.curve s := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-x⌋
  rw [← eq]
  change 0 ≤ f y
  by_contra! neg
  have lo : x ≤ y := by unfold y; linarith [Int.floor_le (s-x)]
  have hi : y ≤ x + 1 := by unfold y; linarith [Int.lt_floor_add_one (s-x)]
  obtain ⟨u,hu,zu⟩ := intermediate_value_Icc' lo cont.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f x) from ⟨neg.le,pos.le⟩)
  obtain ⟨v,hv,zv⟩ := intermediate_value_Icc hi cont.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f (x+1)) from ⟨neg.le,endpos.le⟩)
  have pu := (zero u).mp zu
  have pv := (zero v).mp zv
  obtain ⟨r,er,on⟩ := K.section_interval closed pu
    (conn.subset_connectedComponentIn ⟨mem_range_self _,pu⟩ (Subset.refl _)
      (show K.curve v ∈ range K.curve ∩ P from ⟨mem_range_self _,pv⟩))
  rcases le_or_gt r x with h|h
  · exact off (on x (by rw [uIcc_of_ge (h.trans hu.1)]; exact ⟨h,hu.1⟩))
  rcases le_or_gt y r with k|k
  · exact neg.ne ((zero y).mpr (on y (by rw [uIcc_of_le (hu.2.trans k)]; exact ⟨hu.2,k⟩)))
  exact knot_distinct K (k.trans_le hv.1) (hv.2.trans_lt (by linarith)) er

end
end Tame.Ray.Box
