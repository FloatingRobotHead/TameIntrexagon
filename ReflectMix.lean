module

public import ReflectFrame

@[expose] public section

/-!
# Incidence equations with corrected frame heights

Both colors use the same correction of the observed frame. The heights
at V and D are always those of the original knot.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

structure AdjustedHits (n : Space) (r : Corrections) (F : Field) (e : ℝ)
    (z : TestPoint D.τ) : Prop where
  red : D.adjustedRay n r false z.1 (D.value false z) -
    e • F false (vertices K D.w z.1,D.value false z) = travel K (z.1.1,z.2.1)
  blue : D.adjustedRay n r true z.1 (D.value true z) -
    e • F true (vertices K D.w z.1,D.value true z) = travel K (z.1.1,z.2.2.1)

private theorem hit_defect {H : Space →ₗ[ℝ] ℝ} {s t y : Space} {e b : ℝ}
    (he : e ≠ 0) (eq : s - e • y = t) :
    (H s - H t) / (b * e) = H y / b := by
  rw [← eq,map_sub,map_smul,smul_eq_mul,sub_sub_cancel,mul_comm e]
  exact mul_div_mul_right _ _ he

theorem adjusted_mix {P : Set Space} (A : PlaneEquation P)
    {x : TestPoint D.τ} (real : D.Real x) (strict : D.strict x) :
    ∀ᶠ z in 𝓝 x, ∀ (r : Corrections) (F : Field) (e : ℝ), 0 < e →
      D.AdjustedHits A.n r F e z →
      mix (D.cols z) (fun k => D.heights A r z k / e) = D.target A.H F z := by
  filter_upwards [D.adjustedRay_eq real strict,
    ((D.distAt_cont false).tendsto x).eventually_ne (zero_lt_one.trans real.fit.beyondRed).ne',
    ((D.distAt_cont true).tendsto x).eventually_ne (zero_lt_one.trans real.fit.beyondBlue).ne']
    with z heq hb hd r F e pe h
  obtain ⟨red,blue⟩ := h
  rw [heq] at red blue
  have key := signedCols_mix (D.adjustedSix A.n r z) A.H A.d D.p (D.sample false z)
    (D.sample true z) hb hd pe.ne'
  simp_rw [D.heights_eq A] at key
  exact key.trans (Prod.ext (hit_defect pe.ne' red) (hit_defect pe.ne' blue))

end
end Tame.Ray.Box.ConeTest
