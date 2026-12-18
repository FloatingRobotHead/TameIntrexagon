module

public import Tame.Stability

@[expose] public section

/-!
# Continuous motions along the fibers of a linear functional

The displacement may vary continuously with height. On each fixed
fiber the spatial cutoff gives a common contraction bound. The inverse
at a target point uses that target's height, which the motion preserves.
-/
namespace Tame
open scoped NNReal

theorem fiber_motion (L : Space →L[ℝ] ℝ) (d : ℝ → Space) (cd : Continuous d)
    (perp : ∀ u, L (d u) = 0) (w : Space → ℝ) (cw : Continuous w)
    {c : ℝ≥0} (hc : c < 1)
    (lip : ∀ u x y, dist (w x • d u) (w y • d u) ≤ (c:ℝ)*dist x y) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      ∀ t x, H t x = x + (t:ℝ) • (w x • d (L x)) := by
  let F (t : Time) (x : Space) := x + (t:ℝ) • (w x • d (L x))
  let f (z : Time × Space) (x : Space) := z.2 - (z.1:ℝ) • (w x • d (L z.2))
  have contr (z : Time × Space) : ContractingWith c (f z) := by
    refine ⟨hc,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    calc
      dist (f z x) (f z y) = ‖(z.1:ℝ)‖ * dist (w x • d (L z.2)) (w y • d (L z.2)) := by
        simp [f,dist_eq_norm,sub_sub_sub_cancel_left,← smul_sub,norm_smul,norm_sub_rev]
      _ ≤ 1 * dist (w x • d (L z.2)) (w y • d (L z.2)) :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs,abs_of_nonneg z.1.2.1]
          using z.1.2.2) dist_nonneg
      _ ≤ _ := by simpa using lip (L z.2) x y
  let inv (z : Time × Space) := (contr z).fixedPoint (f z)
  have fixed (z : Time × Space) : f z (inv z) = inv z := (contr z).fixedPoint_isFixedPt.eq
  have height (z : Time × Space) : L (inv z) = L z.2 := by
    simpa [f,perp] using (congrArg L (fixed z)).symm
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by dsimp [F]; fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x)
      (by simp [f,F,Function.IsFixedPt,perp])).symm
    right_inv := fun y => by
      have e := fixed (t,y)
      change y - (t:ℝ) • (w (inv (t,y)) • d (L y)) = inv (t,y) at e
      dsimp only [F]
      rw [height]
      exact (eq_add_of_sub_eq e).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H,cf,ci,fun _ _ => rfl⟩

end Tame
