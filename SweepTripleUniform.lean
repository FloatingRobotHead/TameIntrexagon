module

public import SweepTripleSample

@[expose] public section

/-! Uniformity in the entire station interval. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem uniform (K : Knot) (c p μ κ R : ℝ) (b : Bool) (hc : 0 < c)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : Clock) (fun _ => 3), ∀ r ∈ Icc (0 : ℝ) R,
      ∀ e : Model.Point, |t 1 - t 0| < δ → ‖e‖ < δ →
        ‖finiteHit K c p μ κ b t r e - limitingHit K c p μ b t r‖ ≤ ε := by
  classical
  by_contra bad
  push Not at bad
  let d (i : ℕ) := 1 / ((i : ℝ) + 1)
  have cp : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t bt r br e ht hx fail using fun i => bad (d i) (by unfold d; positivity)
  let B := Icc (0 : Clock) (fun _ => 3) ×ˢ Icc (0 : ℝ) R
  have mem (i : ℕ) : (t i,r i) ∈ B := ⟨bt i,br i⟩
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨u,s⟩,_,φ,mono,conv⟩ := compact.tendsto_subseq (x := fun i => (t i,r i)) mem
  have cgap : Tendsto (fun i => |t i 1 - t i 0|) atTop (𝓝 0) :=
    squeeze_zero (fun i => abs_nonneg _) (fun i => (ht i).le) cp
  have cerr : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun i => norm_nonneg _)
      (fun i => (hx i).le) cp)
  have cc (j : Fin 6) : Tendsto (fun i => t (φ i) j) atTop (𝓝 (u j)) :=
    tendsto_pi_nhds.mp conv.fst_nhds j
  have eq : u 1 = u 0 := sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique ((cc 1).sub (cc 0)).abs (cgap.comp mono.tendsto_atTop)))
  have ch := ((finite_cont K c p μ κ b hc).tendsto _).comp
    (conv.prodMk_nhds (cerr.comp mono.tendsto_atTop))
  have cl := ((limiting_cont K c p μ b hc).tendsto _).comp conv
  have zz := (ch.sub cl).norm
  simp only [collapsed K c p μ κ b s eq,sub_self,norm_zero] at zz
  exact he.not_ge (ge_of_tendsto' zz (fun i => (fail (φ i)).le))

end
end Tame.Ray.Box.ScaleArray.Sweep
