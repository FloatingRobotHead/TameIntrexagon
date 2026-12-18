module

public import SweepLimitCross
public import SweepBehindAxis

@[expose] public section

/-! The limit's longitudinal axis passes through the blended rear vertex.
For a transverse frame, the two rear endpoints supply opposite signs on
this axis and the segment exclusion places every axial intersection
strictly behind P. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set
noncomputable section

theorem Limit.behind {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {P M : Space} {C : Set Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (s : Limit p b μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (off : H M ≠ d) (base : H P = d)
    (plane : ∀ F ∈ C, H F = d) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < area l x (longitudinal s.A s.W s.Z p) (transverse s.W s.Z b))
    (exclude : ∀ Y ∈ segment ℝ s.W s.Z, ∀ F ∈ C, P ∉ segment ℝ Y F) :
    ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0 := by
  let R := (1-p) • s.W + p • s.Z
  let U := longitudinal s.A s.W s.Z p
  have rel : R-P = (1-s.a) • U := by
    rw [s.fixed_position fixed]
    unfold U R longitudinal
    module
  have long : l (R-P) < 0 := by
    rw [rel,map_smul,smul_eq_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr s.order.1) hl
  have cross : x (R-P) = 0 := by
    rw [rel,map_smul,show x U = 0 from ax,smul_zero]
  have apart : x (s.Z-s.W) ≠ 0 := by
    intro e
    unfold area at hd
    rw [ax,zero_mul,sub_zero] at hd
    cases b <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,map_neg,e,neg_zero,
      mul_zero,lt_self_iff_false] at hd
  have on : H R = d := by
    simp only [R,map_add,map_smul,smul_eq_mul,plane s.W hw,plane s.Z hz]
    ring
  have belong : R ∈ segment ℝ s.W s.Z := ⟨1-p,p,(sub_pos.mpr hs).le,hp.le,sub_add_cancel _ _,rfl⟩
  exact behind_of_exclusion off plane base on long cross
    (straddle_of_blend hw hz hp hs cross apart).1 (exclude R belong)

end
end Tame.Ray.Box.ScaleArray.Sweep
