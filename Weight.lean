module
public import PLStrip

/-!
# A finite affine weight vanishing on prescribed rays

For each direction r measure the distance from y to the point
of that ray with parameter ‖y‖. Take the minimum of these distances
and ‖y‖ itself, which keeps the weight defined for an empty family.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

private theorem radial_gap (r : Plane) :
    FiniteAffine slab (fun y => ‖y - ‖y‖ • r‖) := by
  have h := FiniteAffine.norm slab
  have a := ((FiniteAffine.fst slab).sub (h.smul r.1)).abs
  have b := ((FiniteAffine.snd slab).sub (h.smul r.2)).abs
  apply (a.max b).congr
  intro y _
  change max |y.1 - r.1 * ‖y‖| |y.2 - r.2 * ‖y‖| = ‖y - ‖y‖ • r‖
  rw [mul_comm r.1,mul_comm r.2,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rfl

private theorem zero_min_iff {x y : ℝ} (xn : 0 ≤ x) (yn : 0 ≤ y) :
    min x y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro e
    rcases le_total x y with h|h
    · exact Or.inl ((min_eq_left h).symm.trans e)
    exact Or.inr ((min_eq_right h).symm.trans e)
  rintro (rfl | rfl)
  · exact min_eq_left yn
  exact min_eq_right xn

theorem ray_weight (R : Set Plane) (fin : R.Finite) :
    ∃ w : Plane → ℝ, Continuous w ∧ (∀ y, 0 ≤ w y) ∧ FiniteAffine slab w ∧
      ∀ y, w y = 0 ↔ ‖y‖ = 0 ∨ ∃ r ∈ R, y = ‖y‖ • r := by
  induction R, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun y => ‖y‖, continuous_id.norm, norm_nonneg, FiniteAffine.norm slab,
      fun y => by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨w,cw,nn,fw,zero⟩ := ih
    refine ⟨fun y => min (w y) ‖y - ‖y‖ • r‖, cw.min (by fun_prop),
      fun y => le_min (nn y) (norm_nonneg _),fw.min (radial_gap r),?_⟩
    intro y
    rw [zero_min_iff (nn y) (norm_nonneg _),norm_eq_zero,sub_eq_zero,zero]
    simp only [mem_insert_iff,or_and_right,exists_or,exists_eq_left]
    rw [or_assoc]
    exact or_congr_right' fun _ => or_comm

end
end WeakSakuma
end
