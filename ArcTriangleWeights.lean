module

public import Tame.Statement

@[expose] public section

/-!
# Converting a crossing and a piercing to the triangle test

Solving the two affine equations for V and S gives the seven positive
coefficients. Normalizing the two coefficients on W and Z recovers the
original crossing point, with no division by a transverse coordinate.
-/

namespace Tame.Arc

theorem triangle_data {A T S Z W V : Space} {y β q r l j : ℝ}
    (hy : 0 < y) (y1 : y < 1) (pb : 0 < β) (b1 : β < 1)
    (pq : 0 < q) (q1 : q < 1) (pr : 0 < r) (pl : 0 < l) (pj : 0 < j)
    (sum : r+l+j=1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (pierce : (1-q) • T + q • S = r • ((1-β) • Z + β • W) + l • W + j • V) :
    ∃ a z w C t L M : ℝ, 0 < a ∧ 0 < z ∧ 0 < w ∧ 0 < C ∧ 0 < t ∧ 0 < L ∧
      0 < M ∧ z+w-a=1 ∧ -C+t+L+M=1 ∧ V = z • W + w • Z - a • A ∧
      S = (-C) • T + t • V + L • W + M • ((z/(z+w)) • W + (w/(z+w)) • Z) := by
  have zsum : β/y + (1-β)/y = 1/y := by
    rw [← add_div, show β + (1-β) = 1 by ring]
  refine ⟨(1-y)/y, β/y, (1-β)/y, (1-q)/q, j/q, l/q, r/q,
    div_pos (sub_pos.mpr y1) hy, div_pos pb hy, div_pos (sub_pos.mpr b1) hy,
    div_pos (sub_pos.mpr q1) pq, div_pos pj pq, div_pos pl pq, div_pos pr pq,
    ?_, ?_, ?_, ?_⟩
  · rw [zsum, ← sub_div, div_eq_iff hy.ne']
    ring
  · rw [← neg_div, ← add_div, ← add_div, ← add_div, div_eq_iff pq.ne']
    linarith only [sum]
  · have eq : y • V = (1-β) • Z + β • W - (1-y) • A :=
      eq_sub_iff_add_eq'.mpr cross
    calc
      V = y⁻¹ • (y • V) := by rw [smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
      _ = _ := by rw [eq]; simp only [div_eq_mul_inv]; module
  · rw [zsum, one_div, div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ hy.ne', div_mul_cancel₀ _ hy.ne']
    have eq : q • S = r • ((1-β) • Z + β • W) + l • W + j • V - (1-q) • T :=
      eq_sub_iff_add_eq'.mpr pierce
    calc
      S = q⁻¹ • (q • S) := by rw [smul_smul, inv_mul_cancel₀ pq.ne', one_smul]
      _ = _ := by rw [eq]; simp only [div_eq_mul_inv]; module

end Tame.Arc
