module

public import Tame.Displacement
public import Tame.Model

@[expose] public section

/-!
# Boundary directions of the two-column cone

The angular coefficients multiply unsigned columns. On an axis, either
the axis column carries the prescribed sign or both contributing columns
are off the axis and their signs in angular order are forced.
-/

namespace Tame.Ray.Box.ConeTest
open Displacement
noncomputable section

variable {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)

include sec in
theorem sweep_axis_pair {i j : Fin 6} (ij : i < j)
    {u v s t : ℝ} (st : 0 < s * t) (b : Bool)
    (eq : pairMix (f i) (f j) u v = (if b then (0,t) else (t,0))) :
    (i = (if b then 5 else 0) ∧ 0 < s*u) ∨
    (j = (if b then 5 else 0) ∧ 0 < s*v) ∨
    (i ≠ (if b then 5 else 0) ∧ j ≠ (if b then 5 else 0) ∧
      0 < (if b then -s else s)*u ∧ 0 < -(if b then -s else s)*v) := by
  have pos : 0 < det (f i) (f j) := sub_pos.mpr (sec.det i j ij)
  have px (k : Fin 6) (h : k < 5) : 0 < (f k).1 := by
    have p := sec.det k 5 h
    rw [sec.Dx,mul_zero] at p
    exact pos_of_mul_pos_left p sec.Dy.le
  have py (k : Fin 6) (h : 0 < k) : 0 < (f k).2 := by
    have p := sec.det 0 k h
    rw [sec.Vy,zero_mul] at p
    exact pos_of_mul_pos_right p sec.Vx.le
  obtain ⟨hu,hv⟩ := cramer_unique pos.ne' eq
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at hu hv ⊢
    have jp : 0 < j := by omega
    have first : 0 < s * u := by
      rw [← hu,← mul_div_assoc]
      simp only [det,zero_mul,sub_zero,← mul_assoc]
      exact div_pos (mul_pos st (py j jp)) pos
    by_cases h : i = 0
    · exact .inl ⟨h,first⟩
    refine .inr (.inr ⟨h,jp.ne',first,?_⟩)
    rw [← hv,← mul_div_assoc]
    simp only [det,mul_zero,zero_sub,neg_mul_neg]
    rw [mul_comm (f i).2 t,← mul_assoc]
    exact div_pos (mul_pos st (py i (by omega))) pos
  · simp only [↓reduceIte,neg_neg] at hu hv ⊢
    have ip : i < 5 := by omega
    have second : 0 < s * v := by
      rw [← hv,← mul_div_assoc]
      simp only [det,mul_zero,sub_zero]
      rw [mul_comm (f i).1 t,← mul_assoc]
      exact div_pos (mul_pos st (px i ip)) pos
    by_cases h : j = 5
    · exact .inr (.inl ⟨h,second⟩)
    refine .inr (.inr ⟨ip.ne,h,?_,second⟩)
    rw [← hu,← mul_div_assoc]
    simp only [det,zero_mul,zero_sub,neg_mul_neg,← mul_assoc]
    exact div_pos (mul_pos st (px j (by omega))) pos

include sec in
/-- Increasing the relative horizontal weight preserves every strict
lower slope comparison. -/
theorem sweep_horizontal_ratio {x y u v : ℝ} (hx : 0 < x) (hv : 0 < v)
    (ratio : v ≤ u) (i : Fin 6) (h : 0 < det (x,y) (f i)) :
    0 < det (u*x,v*y) (f i) := by
  have e : det (u*x,v*y) (f i) =
      v * det (x,y) (f i) + ((u-v)*x) * (f i).2 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hv h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hx.le) (sec.first i).2.1)

include sec in
/-- Increasing the relative vertical weight preserves every strict
upper slope comparison. -/
theorem sweep_vertical_ratio {x y u v : ℝ} (hy : 0 < y) (hu : 0 < u)
    (ratio : u ≤ v) (i : Fin 6) (h : 0 < det (f i) (x,y)) :
    0 < det (f i) (u*x,v*y) := by
  have e : det (f i) (u*x,v*y) =
      u * det (f i) (x,y) + ((v-u)*y) * (f i).1 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hu h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hy.le) (sec.first i).1)

end
end Tame.Ray.Box.ConeTest
