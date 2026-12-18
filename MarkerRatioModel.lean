module

public import MarkerRatio
public import PictureEquations

@[expose] public section

/-! The crossing weight controls the transverse ratio even when the
affine image of the model has rank one. -/
namespace Tame.Ray.Box
open Set Model
noncomputable section

private theorem narrow_of_crossing {B : ℝ} {E Q F G T Y : Space} {t u y g r : ℝ}
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (fg : Y = (1-t) • F + t • G) (et : Y = (1-u) • E + u • T)
    (hy : 0 < y) (hg : 0 < g) (hr : 0 < r) (sum : y+g+r = 1)
    (q : Q = y • Y + g • G + r • T) (bound : g * (1-t) < B*t) :
    Triangle.Narrow E Q F G T B := by
  let z := u⁻¹ * t
  let w := u⁻¹ * (1-t)
  let a := u⁻¹ * (1-u)
  have pos := inv_pos.mpr hu.1
  have den : z+w = u⁻¹ := by dsimp [z,w]; ring
  have total : z+w-a = 1 := by
    rw [den]
    dsimp [a]
    linear_combination inv_mul_cancel₀ hu.1.ne'
  have st : z/(z+w) = t := by
    rw [den]
    exact (div_eq_iff pos.ne').mpr (mul_comm _ _)
  have sf : w/(z+w) = 1-t := by
    rw [den]
    exact (div_eq_iff pos.ne').mpr (mul_comm _ _)
  refine ⟨⟨a,z,w,r,g,y,mul_pos pos (sub_pos.mpr hu.2),mul_pos pos ht.1,
    mul_pos pos (sub_pos.mpr ht.2),hr,hg,hy,total,by linarith only [sum],?_,?_⟩,?_⟩
  · have key : u • T = t • G + (1-t) • F - (1-u) • E := by
      rw [add_comm (t • G),← fg,et,add_sub_cancel_left]
    calc
      _ = u⁻¹ • (u • T) := (inv_smul_smul₀ hu.1.ne' T).symm
      _ = _ := by rw [key]; dsimp [z,w,a]; module
  · rw [q,st,sf,fg]
    module
  change g * w < B * z
  dsimp only [w,z]
  rw [mul_left_comm g,mul_left_comm B]
  exact mul_lt_mul_of_pos_left bound pos

theorem Presented.narrow {u v p μ B : ℝ} {A Q F G T : Space}
    (h : Presented u v p μ A Q F G T)
    (bound : (Model.ξ μ u + u * Model.X μ v) / (p - Model.X μ v) < B) :
    Triangle.Narrow A Q F G T B := by
  obtain ⟨hu,uv,⟨_,_,t,b,y,g,r,ht,hb,fg,et,hy,hg,hr,sum,q⟩,eqQ,eqT⟩ := h
  let J := pentagonMap A F G p
  have mix (X Y : ℝ × ℝ) (c : ℝ) :
      J ((1-c) • X + c • Y) = (1-c) • J X + c • J Y := by
    simpa only [zero_smul,add_zero] using
      pentagonMap_mix A F G p X Y X (1-c) c 0 (by ring)
  have jf : J (1,-p) = F := pentagonMap_left _ _ _ _
  have jg : J (1,1-p) = G := pentagonMap_right _ _ _ _
  have ja : J (0,0) = A := pentagonMap_zero _ _ _ _
  have jt : J (v,-ξ μ v) = T := eqT
  refine narrow_of_crossing (Y := J (1,-X μ v)) ht hb ?_ ?_ hy hg hr sum ?_ ?_
  · rw [fg,mix,jf,jg]
  · rw [et,mix,ja,jt]
  · rw [← eqQ,q,pentagonMap_mix _ _ _ _ _ _ _ _ _ _ sum,pentagonMap_right,eqT]

  have tEq : p - X μ v = t := by
    have snd := congrArg Prod.snd fg
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at snd
    linarith only [snd]
  have num : ξ μ u + u * X μ v = g * (1-t) := by
    have fst := congrArg Prod.fst q
    have snd := congrArg Prod.snd q
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at fst snd
    have ex : X μ v * v = ξ μ v := div_mul_cancel₀ _ (zero_lt_one.trans (hu.trans uv)).ne'
    linear_combination snd + X μ v * fst + r * ex - g * tEq
  rw [num,tEq] at bound
  exact (div_lt_iff₀ ht.1).mp bound

theorem Presented.narrow_bound {u v p μ upper α : ℝ} {A Q F G T : Space}
    (h : Presented u v p μ A Q F G T) (ha : 0 < α) (ap : α ≤ p)
    (hu : u ≤ upper) (hμ : 0 < μ) (ma : 2*μ < α) :
    Triangle.Narrow A Q F G T (4*upper*μ/α + μ/α) := by
  have d := (Triangle.ratio_bound_free (p := 1-p) ha (by simpa using ap)
    (h.1.trans h.2.1) h.1 hu hμ ma).2.2
  rw [sub_sub_cancel,← mul_div_assoc] at d
  exact h.narrow (d.trans_lt (lt_add_of_pos_right _ (div_pos hμ ha)))

end
end Tame.Ray.Box
