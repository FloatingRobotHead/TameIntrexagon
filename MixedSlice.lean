module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Slicing the triangle between two stations

With the last vertex at the origin, the coefficient of Y at station v
ranges from zero to the weight of Y on the edge YG. The signed transverse
coordinate relative to the ray through G determines that coefficient.
-/
namespace Tame.Triangle
open Set

private theorem slope_weight {d w u : ℝ} (hu : 0 < u) (h : d ∈ uIoo 0 (w*u)) :
    ∃ a : ℝ, 0 < a ∧ a < u ∧ a*w = d := by
  rw [uIoo_eq_union] at h
  rcases h with ⟨pos,less⟩ | ⟨less,neg⟩
  · have hw := pos_of_mul_pos_left (pos.trans less) hu.le
    exact ⟨d/w,div_pos pos hw,(div_lt_iff₀ hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne'⟩
  · have hw := neg_of_mul_neg_left (less.trans neg) hu.le
    exact ⟨d/w,div_pos_of_neg_of_neg neg hw,(div_lt_iff_of_neg hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne⟩

theorem mixed_slice {y v t q r z : ℝ} (hy : y < v) (hv : 0 < v) (ht : v < t)
    (h : (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y))) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
      v = a*y+b*t ∧ q*v = a*z+b*(r*t) := by
  have ty := sub_pos.mpr (hy.trans ht)
  have tp := hv.trans ht
  rw [mul_div_assoc] at h
  obtain ⟨a,ha,small,eq⟩ := slope_weight (div_pos (sub_pos.mpr ht) ty) h
  have a1 : a < 1 := small.trans ((div_lt_one ty).mpr (sub_lt_sub_left hy t))
  have av : a*y < v := (mul_lt_mul_of_pos_left hy ha).trans (mul_lt_of_lt_one_left hv a1)
  let b := (v-a*y)/t
  have hb : 0 < b := div_pos (sub_pos.mpr av) tp
  have bt : b*t = v-a*y := div_mul_cancel₀ _ tp.ne'
  refine ⟨a,b,1-a-b,ha,hb,?_,by ring,by linarith only [bt],?_⟩
  · apply pos_of_mul_pos_left _ tp.le
    linarith only [bt,(lt_div_iff₀ ty).mp small]
  · linarith only [eq,congrArg (fun x => r*x) bt]

end Tame.Triangle
