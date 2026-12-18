module

public import CylinderCoordinates
public import PlaneLoop
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Order.Monotone.Union
public import Mathlib.Order.Interval.Set.OrderIso

@[expose] public section

/-!
# Independent changes of the planar and height coordinates

A block homeomorphism takes a horizontal loop into another horizontal
plane, so both loops are unknotted. For nested slabs we also normalize
two symmetric intervals by one increasing piecewise affine homeomorphism.
-/
namespace Tame.Cylinder
open Set
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

def block (f : P ≃ₜ P) (g : ℝ ≃ₜ ℝ) : Space ≃ₜ Space := realize (f.prodCongr g)

private theorem horizontal {u : ℝ → P} (c : Continuous u) (p : Function.Periodic u 1)
    (i : InjOn u (Ico (0:ℝ) 1)) (z : ℝ) :
    IsUnknot (range (fun t => coord.symm (u t,z))) := by
  let v := coord.symm (0,1)
  have nv : v ≠ 0 := by
    intro e
    have h : ((0:P),(1:ℝ)) = 0 := coord.symm.injective (e.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h)
  apply PairArc.projected_in_direction _
    (coord.symm.continuous.comp (c.prodMk continuous_const))
    (fun t => congrArg (fun w => coord.symm (w,z)) (p t))
    (fun _ hs _ ht e => i hs ht (congrArg Prod.fst (coord.symm.injective e))) nv
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ r e
  have h := congrArg coord e
  simp only [v,map_sub,map_smul,coord.apply_symm_apply] at h
  have d : z - z = r * 1 := congrArg Prod.snd h
  rw [sub_self,mul_one] at d
  rw [←d,zero_smul] at e
  exact sub_eq_zero.mp e

theorem block_preserves (f : P ≃ₜ P) (g : ℝ ≃ₜ ℝ) : PreservesRound (block f g) := by
  let e : 𝕋 ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let u (t : ℝ) := Complex.equivRealProdCLM (e t : ℂ)
  have c : Continuous u := Complex.equivRealProdCLM.continuous.comp
    (continuous_subtype_val.comp (e.continuous.comp (AddCircle.continuous_mk' (1:ℝ))))
  have p : Function.Periodic u 1 := fun t =>
    congrArg (fun s => Complex.equivRealProdCLM (e s : ℂ)) (AddCircle.coe_add_period (1:ℝ) t)
  have i : InjOn u (Ico (0:ℝ) 1) := by
    intro x hx y hy h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (x := x) (y := y) (by simpa using hx) (by simpa using hy)).mp
      (e.injective (Circle.ext (Complex.equivRealProdCLM.injective h)))
  apply PreservesRound.of_common_loop (horizontal c p i 0)
  rw [←range_comp]
  have eq : (block f g) ∘ (fun t => coord.symm (u t,0)) =
      fun t => coord.symm (f (u t),g 0) := by
    funext t
    change coord.symm ((f.prodCongr g) (coord (coord.symm (u t,0)))) = _
    rw [coord.apply_symm_apply]
    rfl
  rw [eq]
  exact horizontal (f.continuous.comp c) (fun t => congrArg f (p t)) (f.injective.comp_injOn i) _

theorem two_intervals (r R : ℝ) (hr : 0 < r) (lt : r < R) :
    ∃ g : ℝ ≃ₜ ℝ, g '' Icc (-R) R = Icc (-1) 1 ∧
      g '' Icc (-r) r = Icc (-(1/2)) (1/2) := by
  let d := 2 * (R-r)
  have hd : 0 < d := mul_pos zero_lt_two (sub_pos.mpr lt)
  have hp : 0 < 2*r := mul_pos zero_lt_two hr
  let f (t : ℝ) := if t < -r then (t+r)/d - 1/2 else
    if r < t then (t-r)/d + 1/2 else t/(2*r)
  have mid (t : ℝ) (ht : t ∈ Icc (-r) r) : f t = t/(2*r) := by
    simp only [f,if_neg ht.1.not_gt,if_neg ht.2.not_gt]
  have lo : f (-r) = -(1/2) := by
    rw [mid _ (left_mem_Icc.mpr (neg_le_self hr.le)),div_eq_iff hp.ne']
    ring
  have hi : f r = 1/2 := by
    rw [mid _ (right_mem_Icc.mpr (neg_le_self hr.le)),div_eq_iff hp.ne']
    ring
  have left (t : ℝ) (ht : t ≤ -r) : f t = (t+r)/d - 1/2 := by
    rcases ht.eq_or_lt with rfl|lt'
    · simp [lo]
    exact if_pos lt'
  have right (t : ℝ) (ht : r ≤ t) : f t = (t-r)/d + 1/2 := by
    rcases ht.eq_or_lt with rfl|lt'
    · simp [hi]
    simp only [f,if_neg ((neg_le_self hr.le).trans ht).not_gt,if_pos lt']
  have inc : StrictMono f := by
    have ml : StrictMonoOn f (Iic (-r)) := by
      intro t ht u hu tu
      rw [left _ ht,left _ hu]
      exact sub_lt_sub_right (div_lt_div_of_pos_right (add_lt_add_left tu _) hd) _
    have mm : StrictMonoOn f (Icc (-r) r) := by
      intro t ht u hu tu
      rw [mid _ ht,mid _ hu]
      exact div_lt_div_of_pos_right tu hp
    have mr : StrictMonoOn f (Ici r) := by
      intro t ht u hu tu
      rw [right _ ht,right _ hu]
      exact add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right tu _) hd) _
    have h := ml.union mm isGreatest_Iic (isLeast_Icc (neg_le_self hr.le))
    rw [Iic_union_Icc_eq_Iic (neg_le_self hr.le)] at h
    exact h.Iic_union_Ici mr
  have sur : Function.Surjective f := by
    intro y
    rcases le_total y (-(1/2)) with h|h
    · have q : (y+1/2)*d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      exact ⟨(y+1/2)*d-r,by rw [left _ (by linarith),sub_add_cancel,mul_div_cancel_right₀ _ hd.ne',
        add_sub_cancel_right]⟩
    rcases le_total (1/2) y with k|k
    · have q : 0 ≤ (y-1/2)*d := mul_nonneg (by linarith) hd.le
      exact ⟨(y-1/2)*d+r,by rw [right _ (by linarith),add_sub_cancel_right,
        mul_div_cancel_right₀ _ hd.ne',sub_add_cancel]⟩
    refine ⟨y*(2*r),?_⟩
    have b : y*(2*r) ∈ Icc (-r) r :=
      ⟨by linarith [mul_le_mul_of_nonneg_right h hp.le],
       by linarith [mul_le_mul_of_nonneg_right k hp.le]⟩
    rw [mid _ b,mul_div_cancel_right₀ _ hp.ne']
  have l : f (-R) = -1 := by
    rw [left _ (neg_le_neg lt.le),sub_eq_iff_eq_add,div_eq_iff hd.ne']
    unfold d
    ring
  have u : f R = 1 := by
    rw [right _ lt.le,←eq_sub_iff_add_eq,div_eq_iff hd.ne']
    unfold d
    ring
  let F := inc.orderIsoOfSurjective f sur
  exact ⟨F.toHomeomorph,(F.image_Icc _ _).trans (congrArg₂ Icc l u),
    (F.image_Icc _ _).trans (congrArg₂ Icc lo hi)⟩

end
end Tame.Cylinder
