module

public import UniversalCone

@[expose] public section

/-! Universality is independent of the equation chosen for a fixed plane.
Both the scalar fields and the signed coefficients transform by the ratio
of heights. A negative ratio exchanges the two sides. -/

namespace Tame.Ray.Box.ConeTest
open Set Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem height_ratio {P : Set Space} (A B : PlaneEquation P) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ y, B.H y - B.d = a * (A.H y - A.d) := by
  have mem (C : PlaneEquation P) (w : Space) : w ∈ P ↔ C.H w = C.d := by
    conv_lhs => rw [C.plane]
    rfl
  have scale (y : Space) : B.H y - B.d = B.H A.n * (A.H y - A.d) := by
    have on : y - (A.H y - A.d) • A.n ∈ P := by
      rw [mem A, map_sub, map_smul, A.normalized, smul_eq_mul, mul_one]
      ring
    rw [mem B, map_sub, map_smul, smul_eq_mul] at on
    rw [← on]
    ring
  refine ⟨B.H A.n, ?_, scale⟩
  intro eq
  have h₀ := scale 0
  have h₁ := scale B.n
  rw [eq, zero_mul, map_zero] at h₀
  rw [eq, zero_mul, B.normalized] at h₁
  linarith

private theorem scale_allowed {a c x : ℝ} {f g : ℝ → ℝ}
    (eq : ∀ y, g y = a * f y) (hc : Allowed (upAt f x) (downAt f x) c) :
    Allowed (upAt g x) (downAt g x) (a * c) := by
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨ha, hp⟩ | ⟨ha, hn⟩
    · exact closure_mono (s := {y | 0 < f y}) (t := {y | 0 < g y}) (fun y (hy : 0 < f y) =>
        show 0 < g y by rw [eq]; exact mul_pos ha hy) (hc.1 hp)
    · exact closure_mono (s := {y | f y < 0}) (t := {y | 0 < g y}) (fun y (hy : f y < 0) =>
        show 0 < g y by rw [eq]; exact mul_pos_of_neg_of_neg ha hy) (hc.2 hn)
  · intro h
    rcases mul_neg_iff.mp h with ⟨ha, hn⟩ | ⟨ha, hp⟩
    · exact closure_mono (s := {y | f y < 0}) (t := {y | g y < 0}) (fun y (hy : f y < 0) =>
        show g y < 0 by rw [eq]; exact mul_neg_of_pos_of_neg ha hy) (hc.2 hn)
    · exact closure_mono (s := {y | 0 < f y}) (t := {y | g y < 0}) (fun y (hy : 0 < f y) =>
        show g y < 0 by rw [eq]; exact mul_neg_of_neg_of_pos ha hy) (hc.1 hp)

/-- One equation for the plane can be used across all levels and scales. -/
theorem change_equation {b : D.B} {P : Set Space} {A : PlaneEquation P}
    (h : D.Universal b P A) (B : PlaneEquation P) : D.Universal b P B := by
  obtain ⟨a, ha, scale⟩ := height_ratio A B
  refine ⟨h.1, ?_⟩
  intro g cg
  obtain ⟨z, hz, c, hc, hm⟩ := h.2 (fun i x => a⁻¹ * g i x)
    (fun i => continuous_const.mul (cg i))
  refine ⟨z, hz, fun k => a * c k, ?_, ?_⟩
  · intro k
    exact scale_allowed (fun s => scale (K.curve s)) (hc k)
  · have lin (r : Columns) : mix r (fun k => a * c k) =
        (a * (mix r c).1, a * (mix r c).2) := by
      simp only [mix, Finset.mul_sum, mul_assoc]
    rw [lin, hm]
    simp only [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

end
end Tame.Ray.Box.ConeTest
