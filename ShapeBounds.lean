module

public import Shape

@[expose] public section

/-! An admissible model and its open error budget. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

def Certified (K : Knot) (τ ρ c : ℝ) (q : Shape) (η : ℝ) : Prop :=
  ∀ (z : Base τ) (h : Time) (r s : ℝ),
    r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r →
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) z s →
    ∀ e f : Model.Point, ‖e‖ < η → ‖f‖ < η →
    let b := station c (first K z) (travel K (z,h)) (second K z) (1-q.κ.val) r
    let d := station c (first K z) (travel K (z,h)) (second K z) q.κ.val s
    1 < b ∧ 1 < d ∧ Model.Sectors (Model.changed q.p b d
      (Model.V q.μ q.κ.val b + e) (Model.D q.μ q.κ.val d + f))

def Budget (K : Knot) {τ : ℝ} (E : Errors τ) (ν : ℝ) : Prop :=
  ∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν

end
end Tame.Ray.Box
