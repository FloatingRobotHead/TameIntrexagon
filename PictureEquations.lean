module

public import PicEqSpan

@[expose] public section

/-!
# The affine pentagon equations for an actual cluster

Write Y for the intersection of FG and ET. The two convex presentations
of Y give the positive coefficients of T over E,F,G. The positive
barycentric coordinates of Q give the second marker equation. These
identities hold for a line image too.
-/
namespace Tame.Ray.Box
open Set Model
noncomputable section

private theorem marker_of_crossing {E Q F G T Y : Space} {t u y g r : ℝ}
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (fg : Y = (1-t) • F + t • G) (et : Y = (1-u) • E + u • T)
    (hy : 0 < y) (hg : 0 < g) (hr : 0 < r) (sum : y+g+r = 1)
    (q : Q = y • Y + g • G + r • T) : Nonempty (Triangle.Marker E Q F G T) := by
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
    mul_pos pos (sub_pos.mpr ht.2),hr,hg,hy,total,by linarith only [sum],?_,?_⟩⟩
  · have key : u • T = t • G + (1-t) • F - (1-u) • E := by
      rw [add_comm (t • G),← fg,et,add_sub_cancel_left]
    calc
      _ = u⁻¹ • (u • T) := (inv_smul_smul₀ hu.1.ne' T).symm
      _ = _ := by rw [key]; dsimp [z,w,a]; module
  · rw [q,st,sf,fg]
    module

theorem Presented.marker {u v p μ : ℝ} {A Q F G T : Space} (h : Presented u v p μ A Q F G T) :
    Nonempty (Triangle.Marker A Q F G T) := by
  obtain ⟨_,_,⟨_,_,t,b,y,g,r,ht,hb,fg,et,hy,hg,hr,sum,q⟩,eqQ,eqT⟩ := h
  let J := pentagonMap A F G p
  have mix (X Y : ℝ × ℝ) (c : ℝ) :
      J ((1-c) • X + c • Y) = (1-c) • J X + c • J Y := by
    simpa only [zero_smul,add_zero] using
      pentagonMap_mix A F G p X Y X (1-c) c 0 (by ring)
  have jf : J (1,-p) = F := pentagonMap_left _ _ _ _
  have jg : J (1,1-p) = G := pentagonMap_right _ _ _ _
  have ja : J (0,0) = A := pentagonMap_zero _ _ _ _
  have jt : J (v,-ξ μ v) = T := eqT
  refine marker_of_crossing (Y := J (1,-X μ v)) ht hb ?_ ?_ hy hg hr sum ?_
  · rw [fg,mix,jf,jg]
  · rw [et,mix,ja,jt]
  · rw [← eqQ,q,pentagonMap_mix _ _ _ _ _ _ _ _ _ _ sum,pentagonMap_right,eqT]

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def StationOrder (rev : Bool) : Prop :=
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  if rev then s < r else r < s

theorem pentagon (pic : c.picture) :
    ∃ rev : Bool, c.StationOrder rev ∧ Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev) := by
  rcases pic with h|h
  · refine ⟨false,h.2.1,?_⟩
    simp only [Triangle.Pentagon,Function.comp_apply,curve_fiveTimes]
    exact h.marker
  · refine ⟨true,h.2.1,?_⟩
    simp only [Triangle.Pentagon,Function.comp_apply,curve_fiveTimes]
    exact h.marker

end ScaleArray.Cluster
end
end Tame.Ray.Box
