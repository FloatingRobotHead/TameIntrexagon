module

public import ShapeBounds

@[expose] public section

/-! The progress cutoff puts the stations in a fixed compact interval
above one. Choose the bound on shape parameters before choosing the
shape, then take a separate positive perturbation allowance for each. -/
namespace Tame.Ray.Box
open Set Split Model Metric

theorem certified_shapes (K : Knot) {τ ρ c ε : ℝ}
    (ht : 0 < τ) (hrho : 0 < ρ) (hc : 0 < c) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∃ tol : Shape → ℝ,
      ∀ q, q.Safe a → 0 < tol q ∧ tol q ≤ ε ∧ Certified K τ ρ c q (tol q) := by
  let l := 1 + ρ / max c (diam (range K.curve))
  let u := 1 + lastStation K / c
  have hl : 1 < l := lt_add_of_pos_right _ (div_pos hrho (hc.trans_le (le_max_left _ _)))
  have hf := (bounds_frac hl).1
  let a := min ε (frac l / 8)
  refine ⟨a,lt_min he (by linarith),min_le_left _ _,?_⟩
  have per (q : Shape) : ∃ δ : ℝ, q.Safe a →
      0 < δ ∧ δ ≤ ε ∧ Certified K τ ρ c q δ := by
    by_cases safe : q.Safe a
    · obtain ⟨hp,ps,hm,mp,hk,_⟩ := safe
      have bound (b : ℝ) (lb : l ≤ b) : 4 * q.κ.val < frac b := by
        have small : q.κ.val < frac l / 8 := hk.2.trans_le (min_le_right _ _)
        apply lt_of_lt_of_le (show 4 * q.κ.val < frac l by linarith)
        unfold frac
        rw [div_le_div_iff₀ (by linarith : 0 < l) (by linarith : 0 < b)]
        linarith
      obtain ⟨η,hη,good⟩ := uniform_stability hp.1 (by linarith) hm mp (by linarith) hk.1
        (Icc l u ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
        (fun v hv => ⟨hl.trans_le hv.1.1,hl.trans_le hv.2.1,bound _ hv.1.1,bound _ hv.2.1⟩)
      refine ⟨min ε η,fun _ => ⟨lt_min he hη,min_le_left _ _,?_⟩⟩
      intro z h r s hr hs g t e f ne nf
      have hb := station_interval K ht hc z h (k := 1-q.κ.val)
        ⟨sub_nonneg.mpr q.κ.property.2,sub_le_self _ q.κ.property.1⟩ hr g
      have hd := station_interval K ht hc z h q.κ.property hs t
      refine ⟨hl.trans_le hb.1,hl.trans_le hd.1,?_⟩
      apply good (_,_) ⟨hb,hd⟩ (e,f)
      rw [dist_zero_right, Prod.norm_def]
      exact (max_lt ne nf).trans_le (min_le_right _ _)
    exact ⟨ε,fun h => (safe h).elim⟩
  choose tol htol using per
  exact ⟨tol,htol⟩

end Tame.Ray.Box
