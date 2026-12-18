module

public import SweepTripleLimits

@[expose] public section

/-!
# Signed offsets in fixed coordinates

Dividing each signed area by μ gives its exact limit, even if the
limiting frame degenerates. The slope conclusions require nonzero
longitudinal separation in the limit.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

private theorem diff_error {X Y X' Y' : ℕ → Space} {μ : ℕ → ℝ}
    (ex : Tendsto (fun i => (μ i)⁻¹ • (X i - X' i)) atTop (𝓝 0))
    (ey : Tendsto (fun i => (μ i)⁻¹ • (Y i - Y' i)) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i)⁻¹ • ((X i - Y i) - (X' i - Y' i))) atTop (𝓝 0) := by
  have h := ex.sub ey
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall (fun i => by rw [← smul_sub,sub_sub_sub_comm]))

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

theorem anchor_area_limit :
    Tendsto (fun i => area l x (G i - P i) (A i - P i) / μ i)
      atTop (𝓝 ((g₀-a₀) * area l x U₀ T₀ / 4)) := by
  have ep := error_limit h.pos h.small (fun i => (h.approx i).first)
  have eg := error_limit h.pos h.small (fun i => (h.approx i).last)
  have ea : Tendsto (fun i => (μ i)⁻¹ • (A i - A i)) atTop (𝓝 0) := by
    simp
  refine approx_error l x (diff_error ea ep) (diff_error eg ep) (h.anchor.sub h.first_hit)
    ((h.out h.last).sub (h.out h.first)) ?_
  have cd := ((area_cont l x).tendsto _).comp (h.axis.prodMk_nhds h.transverse)
  apply (((h.last.sub h.first).mul cd).div_const 4).congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply,anchor_area,mul_div_cancel_left₀ _ (h.pos i).ne']

theorem middle_area_limit :
    Tendsto (fun i => area l x (G i - P i) (V i - P i) / μ i)
      atTop (𝓝 ((g₀-a₀) * (3*v₀+1) * area l x U₀ T₀ / 2)) := by
  have ep := error_limit h.pos h.small (fun i => (h.approx i).first)
  have eg := error_limit h.pos h.small (fun i => (h.approx i).last)
  have ev := error_limit h.pos h.small (fun i => (h.approx i).middle)
  refine approx_error l x (diff_error ev ep) (diff_error eg ep) (h.middle_hit.sub h.first_hit)
    ((h.out h.last).sub (h.out h.first)) ?_
  have cd := ((area_cont l x).tendsto _).comp (h.axis.prodMk_nhds h.transverse)
  apply ((((h.last.sub h.first).mul ((h.middle.const_mul 3).add_const 1)).mul cd).div_const 2).congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply,middle_area,mul_div_cancel_left₀ _ (h.pos i).ne']

theorem long_last :
    Tendsto (fun i => l (G i - P i)) atTop (𝓝 ((g₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.last_hit.sub h.first_hit)
  change Tendsto (fun i => l (G i - P i)) atTop _ at hh
  simpa only [add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using hh

theorem long_middle :
    Tendsto (fun i => l (V i - P i)) atTop (𝓝 ((v₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.middle_hit.sub h.first_hit)
  change Tendsto (fun i => l (V i - P i)) atTop _ at hh
  simpa only [add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using hh

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
