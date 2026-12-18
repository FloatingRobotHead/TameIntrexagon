module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-! A stationary scalar profile with both signs of departure has zero second derivative. -/
namespace Tame
open Set Filter Topology

private theorem second_nonpos {f : ℝ → ℝ} {x : ℝ} (df : Differentiable ℝ f)
    (d : deriv f x = 0) (d2 : DifferentiableAt ℝ (deriv f) x)
    (low : ∃ᶠ t in 𝓝 x, f t < f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! pos
  have ev := d2.hasDerivAt.tendsto_slope.eventually_const_lt pos
  rw [eventually_nhdsWithin_iff] at ev
  obtain ⟨a,b,⟨ax,xb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨t,ht,atb⟩ := (low.and_eventually (eventually_mem_set.mpr
    (Ioo_mem_nhds ax xb))).exists
  rcases (show t ≠ x by rintro rfl; exact (lt_irrefl _ ht)).lt_or_gt with tx|xt
  · obtain ⟨c,⟨tc,cx⟩,e⟩ := exists_deriv_eq_slope f tx df.continuous.continuousOn df.differentiableOn
    have s : 0 < slope (deriv f) x c :=
      sub (show c ∈ Ioo a b from ⟨atb.1.trans tc,cx.trans xb⟩) cx.ne
    rw [slope_def_field,d,sub_zero,e] at s
    exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr tx.le))
      (sub_nonpos.mpr cx.le)) s
  · obtain ⟨c,⟨xc,ct⟩,e⟩ := exists_deriv_eq_slope f xt df.continuous.continuousOn df.differentiableOn
    have s : 0 < slope (deriv f) x c :=
      sub (show c ∈ Ioo a b from ⟨ax.trans xc,ct.trans atb.2⟩) xc.ne'
    rw [slope_def_field,d,sub_zero,e] at s
    exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr xt.le))
      (sub_nonneg.mpr xc.le)) s

theorem second_sign {f : ℝ → ℝ} {x : ℝ} (df : Differentiable ℝ f)
    (d : deriv f x = 0) (d2 : DifferentiableAt ℝ (deriv f) x)
    (low : ∃ᶠ t in 𝓝 x, f t < f x) (high : ∃ᶠ t in 𝓝 x, f x < f t) :
    deriv (deriv f) x = 0 := by
  refine le_antisymm (second_nonpos df d d2 low) ?_
  have h := second_nonpos (f := -f) (x := x) df.neg (by simp [d])
    (by simpa using d2.neg) (high.mono fun _ ht => neg_lt_neg ht)
  simpa using h

end Tame
