module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import CylinderDeck

@[expose] public section

/-! Cancel the horizontal linear action of a lift while preserving its height. -/
namespace Tame.Cylinder

theorem normalize (G : Total ≃ₜ Total)
    (hc : ∀ x y, cover (G x) = cover (G y) ↔ cover x = cover y) :
    ∃ A : Total ≃L[ℝ] Total, (∀ x, (A x).2 = x.2) ∧ ∀ (x : Total) (a b : ℤ),
      (G.trans A.toHomeomorph) (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) =
        (G.trans A.toHomeomorph) x + (((a:ℝ),(b:ℝ)),0) := by
  obtain ⟨B,hB⟩ := deck G hc
  let A := B.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨A,fun _ => rfl,fun x a b => ?_⟩
  change A (G (x + (((a:ℝ),(b:ℝ)), (0:ℝ)))) = A (G x) + (((a:ℝ),(b:ℝ)),0)
  rw [hB,map_add]
  exact congrArg (A (G x) + ·) (Prod.ext (B.symm_apply_apply _) rfl)

theorem inverse_deck (F : Total ≃ₜ Total)
    (h : ∀ (x : Total) (a b : ℤ), F (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) =
      F x + (((a:ℝ),(b:ℝ)),0)) :
    ∀ (x : Total) (a b : ℤ), F.symm (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) =
      F.symm x + (((a:ℝ),(b:ℝ)),0) := by
  intro x a b
  apply F.injective
  rw [F.apply_symm_apply,h,F.apply_symm_apply]

end Tame.Cylinder
