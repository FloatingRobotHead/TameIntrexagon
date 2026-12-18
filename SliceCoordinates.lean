module

public import SliceFrame
public import MixedSlice
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# From the slice inequality to an actual crossing

Take the origin at P. In the plane, Y has coordinates (y,z), G has
coordinates (t,rt) and Q has coordinates (v,qv). The linear form cutForm
is constant on the line YG. Only the position of F along that line
and the position of Y within EP remain to be checked.
-/
namespace Tame.Triangle
open Set
noncomputable section

def cutForm (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) : Space →ₗ[ℝ] ℝ :=
  (t-y) • X - (r*t-z) • L

theorem cutForm_apply (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) (V : Space) :
    cutForm L X y z t r V = (t-y)*X V - (r*t-z)*L V := rfl

def SliceGeometry (E Q F G P M : Space) : Prop :=
  Submodule.span ℝ {M-E,F-E,G-E} = ⊤ ∧
  ∃ (Y : Space) (u b i j k : ℝ), u ∈ Ioo (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1 ∧
    0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧
    Y = u • E + (1-u) • P ∧ Y = b • G + (1-b) • F ∧ Q = i • Y + j • G + k • P

private theorem fraction {y f t : ℝ} (lo : f < y) (hi : y < t) :
    ∃ b : ℝ, b ∈ Ioo (0:ℝ) 1 ∧ b*t+(1-b)*f=y := by
  have gap := sub_pos.mpr (lo.trans hi)
  refine ⟨(y-f)/(t-f),⟨div_pos (sub_pos.mpr lo) gap,
    (div_lt_one gap).mpr (sub_lt_sub_right hi _)⟩,?_⟩
  linear_combination div_mul_cancel₀ (y-f) gap.ne'

theorem slice_geometry {E Q F G P M Y : Space} {H L X : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hq : H Q = d) (hf : H F = d)
    (hg : H G = d) (hp : H P = d) {u y v t q r z : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (edge : Y = u • E + (1-u) • P)
    (ly : L (Y-P) = y) (xy : X (Y-P) = z) (lv : L (Q-P) = v)
    (xv : X (Q-P) = q*v) (lg : L (G-P) = t) (xg : X (G-P) = r*t)
    (center : cutForm L X y z t r F = cutForm L X y z t r G)
    (lf : L (F-P) < y) (hy : y < v) (hv : 0 < v) (ht : v < t)
    (slice : (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y))) :
    SliceGeometry E Q F G P M := by
  let D := cutForm L X y z t r
  have dy : D (Y-P) = t*(z-r*y) := by rw [cutForm_apply,xy,ly]; ring
  have dg : D (G-P) = t*(z-r*y) := by rw [cutForm_apply,xg,lg]; ring
  have neq : z-r*y ≠ 0 := by
    intro eq
    simp [eq] at slice
  have diff : D G ≠ D P :=
    sub_ne_zero.mp (by rw [← map_sub,dg]; exact mul_ne_zero (hv.trans ht).ne' neq)
  have cy : D Y = D G := by
    have eq := dy.trans dg.symm
    rw [map_sub,map_sub] at eq
    linarith only [eq]
  have de : D E ≠ D G := by
    intro same
    have e := cy
    rw [edge,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,same] at e
    apply diff
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1-u)*(D G-D P) = 0 by linear_combination -e)).resolve_left
    exact (sub_pos.mpr hu.2).ne'
  have hfg : L F ≠ L G := by
    intro eq
    have le := lf.trans (hy.trans ht)
    rw [← lg,map_sub,map_sub,eq] at le
    exact lt_irrefl _ le
  obtain ⟨span,inj⟩ := slice_frame off he hf hg center de hfg
  obtain ⟨b,hb,st⟩ := fraction lf (hy.trans ht)
  obtain ⟨i,j,k,hi,hj,hk,total,w₁,w₂⟩ := mixed_slice hy hv ht slice
  have hyH : H Y = d := by rw [edge,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he,hp]; ring
  refine ⟨span,Y,u,b,i,j,k,hu,hb,hi,hj,hk,total,edge,?_,?_⟩
  · apply inj
    · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hyH,hg,hf]; ring
    · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rw [←lg,map_sub,map_sub,←ly,map_sub] at st
      linear_combination -st
    · change D Y = D (b • G + (1-b) • F)
      change D F = D G at center
      rw [cy,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,center]; ring
  · have station : L Q = L (i • Y + j • G + k • P) := by
      simp only [map_add,map_smul,smul_eq_mul]
      rw [map_sub] at lv ly lg
      linear_combination lv + w₁ - i*ly - j*lg - L P * total
    have lateral : X Q = X (i • Y + j • G + k • P) := by
      simp only [map_add,map_smul,smul_eq_mul]
      rw [map_sub] at xv xy xg
      linear_combination xv + w₂ - i*xy - j*xg - X P * total
    apply inj _ _ _ station
    · rw [cutForm_apply,cutForm_apply,station,lateral]
    · simp only [map_add,map_smul,smul_eq_mul,hq,hyH,hg,hp]
      linear_combination -d*total

end
end Tame.Triangle
