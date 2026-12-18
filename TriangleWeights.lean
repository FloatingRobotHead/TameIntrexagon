module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weights for the crossing and the triangle piercing

Use one coordinate for station along AD and two transverse coordinates.
All weights are strictly positive. The radial bound is uniform in the
choice of the two points on the earlier station band.
-/
namespace Tame.Directions

/-- The chord from W to Z meets the axis at station y. Its extrapolation
from the origin to station d gives the coefficients Z and W. -/
private theorem axis_weights {d w z m gw gz : ℝ}
    (hw : 0 < w) (wm : w < m) (hz : 0 < z) (zm : z < m) (md : m < d)
    (nw : gw < 0) (pz : 0 < gz) :
    ∃ Z W y : ℝ, 0 < Z ∧ 0 < W ∧ 1 < Z+W ∧ 0 < y ∧ y < m ∧
      d = Z*z + W*w ∧ 0 = Z*gz + W*gw ∧
      Z/(Z+W)*z + W/(Z+W)*w = y ∧ Z/(Z+W)*gz + W/(Z+W)*gw = 0 := by
  let β := -gw / (gz-gw)
  have h : 0 < gz-gw := sub_pos.mpr (nw.trans pz)
  have hb : 0 < β := div_pos (neg_pos.mpr nw) h
  have hb' : 0 < 1-β := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have eq : β*gz + (1-β)*gw = 0 := by
    have e : β*(gz-gw) = -gw := div_mul_cancel₀ _ h.ne'
    linear_combination e
  let y := β*z + (1-β)*w
  have hy : 0 < y := add_pos (mul_pos hb hz) (mul_pos hb' hw)
  have ym : y < m := by
    dsimp only [y]
    linarith only [mul_lt_mul_of_pos_left zm hb, mul_lt_mul_of_pos_left wm hb']
  let t := d/y
  have gt : 1 < t := (one_lt_div hy).mpr (ym.trans md)
  have pt := zero_lt_one.trans gt
  have sum : t*β + t*(1-β) = t := by ring
  refine ⟨t*β,t*(1-β),y,mul_pos pt hb,mul_pos pt hb',sum.symm ▸ gt,hy,ym,?_,?_,?_,?_⟩
  · rw [mul_assoc, mul_assoc, ← mul_add]
    exact (div_mul_cancel₀ d hy.ne').symm
  · rw [mul_assoc, mul_assoc, ← mul_add, eq, mul_zero]
  · rw [sum, mul_div_cancel_left₀ _ pt.ne', mul_div_cancel_left₀ _ pt.ne']
  · rw [sum, mul_div_cancel_left₀ _ pt.ne', mul_div_cancel_left₀ _ pt.ne', eq]

/-- Where the second chord crosses the transverse axis, the station p stays
between m and n, independently of the order of its endpoints. -/
private theorem chord_weights {u v m n gu gv hu hv r : ℝ}
    (mu : m < u) (un : u < n) (mv : m < v) (vn : v < n)
    (opp : hu*hv < 0) (align : (gu-r)*hv = (gv-r)*hu) :
    ∃ C p : ℝ, 0 < C ∧ m < p ∧ p < n ∧ v = -C*u + (1+C)*p ∧
      gv = -C*gu + (1+C)*r ∧ hv = -C*hu := by
  have ne : hu ≠ 0 := left_ne_zero_of_mul opp.ne
  let C := -hv / hu
  have pc : 0 < C := by
    rcases mul_neg_iff.mp opp with ⟨pu,nv⟩|⟨nu,pv⟩
    · exact div_pos (neg_pos.mpr nv) pu
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos pv) nu
  have eq : hv = -C*hu := by
    rw [neg_mul, show C*hu = -hv from div_mul_cancel₀ _ ne, neg_neg]
  have pos : 0 < 1+C := add_pos zero_lt_one pc
  refine ⟨C,(v+C*u)/(1+C),pc,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_,?_,?_,eq⟩
  · linarith only [mv, mul_lt_mul_of_pos_left mu pc]
  · linarith only [vn, mul_lt_mul_of_pos_left un pc]
  · rw [mul_div_cancel₀ _ pos.ne']
    ring
  · rw [eq] at align
    apply mul_right_cancel₀ ne
    linear_combination -align

/-- A small positive radial displacement at station p gives a point strictly
inside the triangle whose vertices have coordinates (d,0), (z,gz), (y,0). -/
private theorem inside_weights {y z m p n d gz r : ℝ}
    (hy : 0 < y) (ym : y < m) (hz : 0 < z) (zm : z < m)
    (mp : m < p) (pn : p < n) (nd : n < d) (pz : 0 < gz)
    (hr : 0 < r) (small : r*d < gz*(d-n)) :
    ∃ t l j : ℝ, 0 < t ∧ 0 < l ∧ 0 < j ∧ t+l+j = 1 ∧
      p = t*d+l*z+j*y ∧ r = l*gz := by
  let l := r/gz
  have pl : 0 < l := div_pos hr pz
  have el : l*gz = r := div_mul_cancel₀ _ pz.ne'
  have ld : l*d < d-n := by
    apply (mul_lt_mul_iff_left₀ pz).mp
    linear_combination small + d * el
  have pd : 0 < d := by linarith
  have one : 0 < 1-l := by
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_left₀ pd).mp
    linarith
  have dy : 0 < d-y := by linarith
  let t := (p - l*z - (1-l)*y)/(d-y)
  have pt : 0 < t := by
    apply div_pos _ dy
    linarith only [mul_lt_mul_of_pos_left (zm.trans mp) pl,
      mul_lt_mul_of_pos_left (ym.trans mp) one]
  have jt : t < 1-l := by
    apply (div_lt_iff₀ dy).mpr
    linarith only [ld, pn, mul_pos pl hz]
  refine ⟨t,l,1-l-t,pt,pl,sub_pos.mpr jt,by ring,?_,el.symm⟩
  have et : t*(d-y) = p - l*z - (1-l)*y := div_mul_cancel₀ _ dy.ne'
  linear_combination -et

theorem triangle_weights {d u v w z m n gw gz gu gv hu hv r : ℝ}
    (hw : 0 < w) (wm : w < m) (hz : 0 < z) (zm : z < m)
    (mu : m < u) (un : u < n) (mv : m < v) (vn : v < n) (nd : n < d)
    (nw : gw < 0) (pz : 0 < gz) (opp : hu*hv < 0)
    (align : (gu-r)*hv = (gv-r)*hu) (hr : 0 < r) (small : r*d < gz*(d-n)) :
    ∃ A Z W C T L M : ℝ, 0 < A ∧ 0 < Z ∧ 0 < W ∧ 0 < C ∧ 0 < T ∧ 0 < L ∧ 0 < M ∧
      Z+W-A=1 ∧ -C+T+L+M=1 ∧ d=Z*z+W*w ∧ 0=Z*gz+W*gw ∧
      v= -C*u+T*d+L*z+M*(Z/(Z+W)*z+W/(Z+W)*w) ∧
      gv= -C*gu+L*gz+M*(Z/(Z+W)*gz+W/(Z+W)*gw) ∧ hv= -C*hu := by
  obtain ⟨Z,W,y,pZ,pW,gt,hy,ym,ed,eg,ey,e0⟩ :=
    axis_weights hw wm hz zm (mu.trans (un.trans nd)) nw pz
  obtain ⟨C,p,pc,mp,pn,ev,egv,ehv⟩ := chord_weights mu un mv vn opp align
  obtain ⟨t,l,j,pt,pl,pj,sum,ep,er⟩ := inside_weights hy ym hz zm mp pn nd pz hr small
  have pos : 0 < 1+C := add_pos zero_lt_one pc
  refine ⟨Z+W-1,Z,W,C,(1+C)*t,(1+C)*l,(1+C)*j,sub_pos.mpr gt,pZ,pW,pc,
    mul_pos pos pt,mul_pos pos pl,mul_pos pos pj,by ring,?_,ed,eg,?_,?_,ehv⟩
  · linear_combination (1+C) * sum
  · rw [ey,ev,ep]
    ring
  · rw [e0,egv,er]
    ring

end Tame.Directions
