module

public import SweepTripleAlgebra

@[expose] public section

/-!
# First-order limits for moving three-hit configurations

The two axes need only converge. In particular the frame may move much
faster than μ. Errors of size at most μ² in the three curve points do not
change the two normalized areas. Coordinates may be fixed after extraction.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

structure Approximates (A U T P V G : Space) (μ a v g : ℝ) : Prop where
  first : ‖P - outer A U T μ a‖ ≤ μ^2
  middle : ‖V - innerHit A U T μ v‖ ≤ μ^2
  last : ‖G - outer A U T μ g‖ ≤ μ^2

variable {μ : ℕ → ℝ} {X Y : ℕ → Space}

theorem error_limit (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) :
    Tendsto (fun i => (μ i)⁻¹ • (X i - Y i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun i => norm_nonneg _) _ small
  intro i
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos i))]
  calc
    _ ≤ (μ i)⁻¹ * μ i ^ 2 := mul_le_mul_of_nonneg_left (h i) (inv_pos.mpr (pos i)).le
    _ = μ i := by rw [sq,← mul_assoc,inv_mul_cancel₀ (pos i).ne',one_mul]

private theorem true_limit {Y₀ : Space} (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) (cy : Tendsto Y atTop (𝓝 Y₀)) :
    Tendsto X atTop (𝓝 Y₀) := by
  have b : Tendsto (fun i => X i - Y i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) h (by simpa using small.pow 2)
  simpa using b.add cy

theorem approx_error {X' Y' : ℕ → Space} {y₀ x'₀ : Space} {z : ℝ}
    (l x : Space →ₗ[ℝ] ℝ)
    (ey : Tendsto (fun i => (μ i)⁻¹ • (Y i - Y' i)) atTop (𝓝 0))
    (ex : Tendsto (fun i => (μ i)⁻¹ • (X i - X' i)) atTop (𝓝 0))
    (cy : Tendsto Y atTop (𝓝 y₀)) (cx : Tendsto X' atTop (𝓝 x'₀))
    (c : Tendsto (fun i => area l x (X' i) (Y' i) / μ i) atTop (𝓝 z)) :
    Tendsto (fun i => area l x (X i) (Y i) / μ i) atTop (𝓝 z) := by
  have t := (((area_cont l x).tendsto _).comp (ex.prodMk_nhds cy)).add
    (((area_cont l x).tendsto _).comp (cx.prodMk_nhds ey))
  have v := c.add t
  simp only [area,map_zero,zero_mul,mul_zero,sub_zero,add_zero] at v
  apply v.congr'
  apply Eventually.of_forall
  intro i
  simp only [area,Function.comp_apply,map_smul,map_sub,smul_eq_mul,div_eq_mul_inv]
  ring

variable {A U T P V G : ℕ → Space} {a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}

structure Converges (A U T P V G : ℕ → Space) (μ a v g : ℕ → ℝ)
    (A₀ U₀ T₀ : Space) (a₀ v₀ g₀ : ℝ) : Prop where
  approx : ∀ i, Approximates (A i) (U i) (T i) (P i) (V i) (G i) (μ i) (a i) (v i) (g i)
  pos : ∀ i, 0 < μ i
  small : Tendsto μ atTop (𝓝 0)
  anchor : Tendsto A atTop (𝓝 A₀)
  axis : Tendsto U atTop (𝓝 U₀)
  transverse : Tendsto T atTop (𝓝 T₀)
  first : Tendsto a atTop (𝓝 a₀)
  middle : Tendsto v atTop (𝓝 v₀)
  last : Tendsto g atTop (𝓝 g₀)

namespace Converges
variable (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
include h

private theorem lat {s : ℕ → ℝ} {s₀ : ℝ} (cs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun i => Model.ξ (μ i) (s i) • T i) atTop (𝓝 0) := by
  simpa [Model.ξ] using ((h.small.mul cs).sub
    ((h.small.mul (cs.sub_const 1)).div_const 4)).smul h.transverse

theorem out {s : ℕ → ℝ} {s₀ : ℝ} (cs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun i => outer (A i) (U i) (T i) (μ i) (s i)) atTop (𝓝 (A₀ + s₀ • U₀)) := by
  simpa only [outer, sub_zero] using (h.anchor.add (cs.smul h.axis)).sub (h.lat cs)

theorem first_hit : Tendsto P atTop (𝓝 (A₀ + a₀ • U₀)) :=
  true_limit h.small (fun i => (h.approx i).first) (h.out h.first)

theorem last_hit : Tendsto G atTop (𝓝 (A₀ + g₀ • U₀)) :=
  true_limit h.small (fun i => (h.approx i).last) (h.out h.last)

theorem middle_hit : Tendsto V atTop (𝓝 (A₀ + v₀ • U₀)) := by
  apply true_limit h.small (fun i => (h.approx i).middle)
  simpa only [innerHit, add_zero] using (h.anchor.add (h.middle.smul h.axis)).add (h.lat h.middle)

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
