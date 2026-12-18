module

public import Tame.KnotRay
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Uniform linear approximation of all secants of a short parameter interval. -/
namespace Tame
open Set

theorem regular_linear {K : Knot} (h : ContDiff ℝ 1 K.curve) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ≤ b → b-a ≤ δ →
      ∃ v : Space, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        ‖K.curve y - K.curve x - (y-x) • v‖ ≤ ε * |y-x| := by
  obtain ⟨r,hr,near⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      h.continuous_deriv_one.continuousOn) ε e
  refine ⟨min 1 (r/2),lt_min zero_lt_one (by linarith),?_⟩
  intro a b hab small
  let n : ℝ := ⌊a⌋
  have lo : 0 ≤ a - n := Int.fract_nonneg a
  have hi : a - n < 1 := Int.fract_lt_one a
  obtain ⟨le,lt⟩ := le_min_iff.mp small
  let v := deriv K.curve (a - n)
  let g (z : ℝ) := K.curve z - z • v
  have dg (z : ℝ) : HasDerivAt g (deriv K.curve z - v) z := by
    have idv : HasDerivAt (fun t : ℝ => t • v) v z := by
      simpa using (hasDerivAt_id' z).smul_const v
    exact ((h.differentiable one_ne_zero z).hasDerivAt).sub idv
  have bound (z : ℝ) (hz : z ∈ Icc (a-n) (b-n)) : ‖deriv g z‖ ≤ ε := by
    have hz₁ : z ∈ Icc (0:ℝ) 2 := ⟨lo.trans hz.1,by linarith [hz.2]⟩
    have hdist : dist z (a-n) < r := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith [hz.2]
    rw [(dg z).deriv,← dist_eq_norm]
    exact (near z hz₁ (a-n) ⟨lo,by linarith⟩ hdist).le
  have shift (z : ℝ) : K.curve (z - n) = K.curve z := by
    simpa only [n,mul_one] using K.periodic.sub_int_mul_eq (x := z) ⌊a⌋
  have mem (z : ℝ) (hz : z ∈ Icc a b) : z - n ∈ Icc (a-n) (b-n) :=
    ⟨sub_le_sub_right hz.1 _,sub_le_sub_right hz.2 _⟩
  refine ⟨v,?_⟩
  intro x hx y hy
  have hxy := (convex_Icc (a-n) (b-n)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (dg z).differentiableAt) bound (mem x hx) (mem y hy)
  unfold g at hxy
  rwa [shift,shift,sub_sub_sub_comm,← sub_smul,sub_sub_sub_cancel_right,Real.norm_eq_abs] at hxy

end Tame
