module

public import Tame.Stability

@[expose] public section

/-!
# A radial cutoff for the local motion

The cutoff is one up to distance ε and zero from distance 3ε onward.
For each fixed displacement of norm at most ε, the tapered displacement
is Lipschitz with constant one half.
-/
namespace Tame

theorem fiber_gate {ε : ℝ} (pos : 0 < ε) (p : Space) (d : ℝ → Space)
    (small : ∀ u, ‖d u‖ ≤ ε) :
    ∃ w : Space → ℝ, Continuous w ∧
      (∀ x, dist x p ≤ ε → w x = 1) ∧
      (∀ x, 3*ε ≤ dist x p → w x = 0) ∧
      (∀ (u : ℝ) (x y : Space), dist (w x • d u) (w y • d u) ≤ (1/2:ℝ)*dist x y) := by
  let f (x : Space) := (3*ε - dist x p)/(2*ε)
  let w (x : Space) := max 0 (min 1 (f x))
  have h : 0 < 2*ε := by positivity
  refine ⟨w,by unfold w f; fun_prop,?_,?_,?_⟩
  · intro x hx
    have one : 1 ≤ f x := (le_div_iff₀ h).mpr (by linarith)
    unfold w
    rw [min_eq_left one,max_eq_right zero_le_one]
  · intro x hx
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) h.le))
  intro u x y
  have cut : |w x - w y| ≤ |f x - f y| := by
    refine (abs_max_sub_max_le_max 0 (min 1 (f x)) 0 (min 1 (f y))).trans ?_
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ))]
    simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ))] using
      abs_min_sub_min_le_max 1 (f x) 1 (f y)
  have lip : |f x - f y| ≤ dist x y / (2*ε) := by
    unfold f
    rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos h,abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le x y p) h.le
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (cut.trans lip) (small u) (norm_nonneg _)
    (div_nonneg dist_nonneg h.le)).trans_eq (by field_simp)

end Tame
