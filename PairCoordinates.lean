module

public import PairSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! The round circle in coordinates with real height and complex fibers. -/
namespace Tame.PairArc
open Set
noncomputable section

def coordinates : Space ≃ₜ E where
  toFun x := (x 0, (⟨x 1,x 2⟩ : ℂ))
  invFun z := !₂[z.1,z.2.re,z.2.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := rfl
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    exact Complex.continuous_im.comp continuous_snd

theorem coordinates_circle :
    coordinates '' roundCircle =
      curve (fun t => (Real.sqrt (1-t^2) : ℂ)) (fun t => -(Real.sqrt (1-t^2) : ℂ)) := by
  rw [roundCircle,← range_comp]
  change range (fun t : ℝ => (Real.cos t, (Real.sin t : ℂ))) = _
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    refine ⟨⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩,?_⟩
    change (Real.sin t : ℂ) = (Real.sqrt (1-Real.cos t^2) : ℂ) ∨
      (Real.sin t : ℂ) = -(Real.sqrt (1-Real.cos t^2) : ℂ)
    rw [show 1-Real.cos t^2 = Real.sin t^2 by linarith [Real.cos_sq_add_sin_sq t],
      Real.sqrt_sq_eq_abs]
    rcases le_total 0 (Real.sin t) with pos|neg
    · exact Or.inl (by rw [abs_of_nonneg pos])
    exact Or.inr (by rw [abs_of_nonpos neg,Complex.ofReal_neg,neg_neg])
  rintro ⟨t,z⟩ ⟨⟨lo,hi⟩,hz⟩
  change -1 ≤ t at lo
  change t ≤ 1 at hi
  change z = (Real.sqrt (1-t^2) : ℂ) ∨ z = -(Real.sqrt (1-t^2) : ℂ) at hz
  rcases hz with rfl | rfl
  · exact ⟨Real.arccos t, Prod.ext (Real.cos_arccos lo hi) (congrArg Complex.ofReal (Real.sin_arccos t))⟩
  exact ⟨-Real.arccos t, by simp only [Real.cos_neg,Real.sin_neg,Real.cos_arccos lo hi,
    Real.sin_arccos,Complex.ofReal_neg]⟩

end
end Tame.PairArc
