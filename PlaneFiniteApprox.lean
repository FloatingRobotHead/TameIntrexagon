module

public import PlaneApprox
public import PlanePerturbApprox

@[expose] public section

/-! Approximate a continuous map up to positive scale by a map on the
whole plane with finitely many zeros. -/
namespace Tame
open Set
local notation "P" => (ℝ × ℝ)

theorem plane_finite_approx {K : Set P} (cp : IsCompact K) (f : C(↥K,P))
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : P → P, Continuous F ∧ {x | F x = 0}.Finite ∧
      ∀ x : K, ∃ r : ℝ, 0 < r ∧ ‖F x.val - r • f x‖ < r*ε := by
  obtain ⟨F,cf,pl,ap⟩ := plane_approx cp f he
  exact plane_perturb_approx cp f F cf pl ap

end Tame
