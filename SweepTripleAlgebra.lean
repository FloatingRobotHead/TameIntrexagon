module

public import Tame.Model
public import Tame.Statement
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The two offsets from the line through an outer pair of hits

In the frame with axes U and T, the two outer stations a and g are on
the negative ray, the intermediate station v on the positive ray. Reversing
the colors reverses T. The signed areas below use the same oriented line PG.
No division by a determinant or by a slope occurs.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
noncomputable section

def outer (A U T : Space) (μ s : ℝ) := A + s • U - Model.ξ μ s • T

def innerHit (A U T : Space) (μ s : ℝ) := A + s • U + Model.ξ μ s • T

def area (l x : Space →ₗ[ℝ] ℝ) (R S : Space) := l R * x S - x R * l S

variable (l x : Space →ₗ[ℝ] ℝ) (A U T : Space) (μ a v g : ℝ)

theorem outer_diff :
    outer A U T μ g - outer A U T μ a =
      (g-a) • (U - (3*μ/4) • T) := by
  unfold outer Model.ξ
  module

theorem anchor_diff :
    A - outer A U T μ a = (-a) • (U - (3*μ/4) • T) + (μ/4) • T := by
  unfold outer Model.ξ
  module

theorem middle_diff :
    innerHit A U T μ v - outer A U T μ a =
      (v-a) • (U - (3*μ/4) • T) + (μ*(3*v+1)/2) • T := by
  unfold innerHit outer Model.ξ
  module

private theorem shear_area (h d w : ℝ) :
    area l x (h • (U - (3*μ/4) • T)) (d • (U - (3*μ/4) • T) + w • T) =
      h*w*area l x U T := by
  simp only [area,map_sub,map_smul,map_add,smul_eq_mul]
  ring

theorem anchor_area :
    area l x (outer A U T μ g - outer A U T μ a) (A - outer A U T μ a) =
      μ * ((g-a) * area l x U T / 4) := by
  rw [outer_diff,anchor_diff,shear_area]
  ring

theorem middle_area :
    area l x (outer A U T μ g - outer A U T μ a)
        (innerHit A U T μ v - outer A U T μ a) =
      μ * ((g-a) * (3*v+1) * area l x U T / 2) := by
  rw [outer_diff,middle_diff,shear_area]
  ring

theorem area_cont : Continuous (fun z : Space × Space => area l x z.1 z.2) := by
  have hl := l.continuous_of_finiteDimensional
  have hx := x.continuous_of_finiteDimensional
  exact ((hl.comp continuous_fst).mul (hx.comp continuous_snd)).sub
    ((hx.comp continuous_fst).mul (hl.comp continuous_snd))

/-- In the fixed (l,x) coordinates based at P, subtract the slope of PG
from the transverse coordinate of X. -/
theorem lateral (P G X : Space) (hg : l (G-P) ≠ 0) :
    x (X-P) - x (G-P) / l (G-P) * l (X-P) = area l x (G-P) (X-P) / l (G-P) := by
  unfold area
  field_simp

theorem slopes (P G V : Space) (hg : l (G-P) ≠ 0) (hv : l (V-P) ≠ 0) :
    x (V-P) / l (V-P) - x (G-P) / l (G-P) =
      area l x (G-P) (V-P) / (l (G-P) * l (V-P)) := by
  unfold area
  field_simp


/-- Explicit slack at both ends allows open inequalities at the row limit. -/
theorem area_bounds {m u d D μ a v g Δ : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (ha : 1 ≤ a) (hav : m ≤ v-a) (hvg : m ≤ g-v)
    (hg : g ≤ u) (hd : 0 < d) (hΔ : d ≤ Δ) (hD : Δ ≤ D) :
    μ * (m*d/4) < μ * ((g-a) * Δ / 4) ∧
    μ * ((g-a) * Δ / 4) < μ * ((g-a) * (3*v+1) * Δ / 2) ∧
    μ * ((g-a) * (3*v+1) * Δ / 2) < μ * (2*u^2*D) := by
  have hp : 0 < Δ := hd.trans_le hΔ
  have hu : 0 < u := by linarith
  have hga : 0 < g-a := by linarith
  have hv : (1:ℝ) < v := by linarith
  refine ⟨mul_lt_mul_of_pos_left ?_ hμ,mul_lt_mul_of_pos_left ?_ hμ,
    mul_lt_mul_of_pos_left ?_ hμ⟩
  · linarith only [mul_lt_mul_of_pos_right (show m < g-a by linarith) hd,
      mul_le_mul_of_nonneg_left hΔ hga.le]
  · linarith only [mul_lt_mul_of_pos_left hv (mul_pos hga hp),mul_pos hga hp]
  · have w : (g-a)*(3*v+1) < u*(4*u) :=
      mul_lt_mul_of_pos_right (show g-a < u by linarith) (by linarith) |>.trans_le
        (mul_le_mul_of_nonneg_left (by linarith) hu.le)
    linarith only [mul_lt_mul_of_pos_right w hp,
      mul_le_mul_of_nonneg_left hD (sq_nonneg u)]

end
end Tame.Ray.Box.ScaleArray.Sweep
