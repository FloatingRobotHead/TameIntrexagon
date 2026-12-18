module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict pentagon weights

The lower inequality places the crossing inside the unit vertical segment.
The upper inequality is exactly the positivity condition for the weight
at the crossing in the triangle with vertices D, Z and the crossing.
-/
namespace Tame.Triangle

theorem pentagon_weights {p b d x y : ℝ} (hb : 1 < b) (bd : b < d)
    (hp : p < 1) (hx : 0 < x) (hy : 0 < y) (low : y < d*p)
    (high : (d-1)*x + (b-1)*y < (d-b)*(1-p)) :
    ∃ a z w t l m : ℝ, 0 < a ∧ 0 < z ∧ 0 < w ∧ 0 < t ∧ 0 < l ∧ 0 < m ∧
      z+w-a=1 ∧ t+l+m=1 ∧ z+w=d ∧ z*(1-p) + w*(-p) = -y ∧
      b = t*d+l+m ∧ x = t*(-y)+l*(1-p)+m*(-y/d) := by
  let z := d*p-y
  let w := d*(1-p)+y
  let t := (b-1)/(d-1)
  let l := (d*x+b*y)/w
  let m := 1-t-l
  have pb := zero_lt_one.trans hb
  have pd := pb.trans bd
  have pa := sub_pos.mpr (hb.trans bd)
  have pz : 0 < z := sub_pos.mpr low
  have pw : 0 < w := add_pos (mul_pos pd (sub_pos.mpr hp)) hy
  have pt : 0 < t := div_pos (sub_pos.mpr hb) pa
  have pl : 0 < l := div_pos (add_pos (mul_pos pd hx) (mul_pos pb hy)) pw
  have et : t*(d-1) = b-1 := div_mul_cancel₀ _ pa.ne'
  have el : l*w = d*x+b*y := div_mul_cancel₀ _ pw.ne'
  have pm : 0 < m := by
    apply pos_of_mul_pos_left _ (mul_pos pw pa).le
    have e : m * (w*(d-1)) = d*((d-b)*(1-p)-((d-1)*x+(b-1)*y)) := by
      dsimp only [m,w] at el ⊢
      linear_combination -(d*(1-p)+y)*et - (d-1)*el
    rw [e]
    exact mul_pos pd (sub_pos.mpr high)
  have eb : t*d+l+m = b := by dsimp only [m]; linear_combination et
  refine ⟨d-1,z,w,t,l,m,pa,pz,pw,pt,pl,pm,?_,?_,?_,?_,eb.symm,?_⟩
  · dsimp only [z,w]; ring
  · dsimp only [m]; ring
  · dsimp only [z,w]; ring
  · dsimp only [z,w]; ring
  · apply mul_right_cancel₀ pd.ne'
    rw [add_mul, mul_assoc m, div_mul_cancel₀ _ pd.ne']
    dsimp only [w] at el
    linear_combination y*eb - el

end Tame.Triangle
