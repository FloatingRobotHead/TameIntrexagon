module

public import SweepTripleSample
public import RowBounds

@[expose] public section

/-!
# Uniform longitudinal and station bounds before passing to limits

The lower bound on the distance between the first and third vertices
survives a small displacement of the third vertex toward the fourth.
All three station factors use the same denominator on a common frame.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Metric
noncomputable section
variable {K : Knot}

private theorem axis_bound (K : Knot) {τ : ℝ} (ht : 0 < τ) (small : τ < 1/4)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ x : FrameBase τ,
      let v := vertices K 0 x
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (p m)‖ := by
  have ca : Continuous (first K (τ := τ)) := K.continuous.comp continuous_fst.subtype_val
  have cw : Continuous (second K (τ := τ)) :=
    K.continuous.comp (continuous_fst.subtype_val.add continuous_snd.subtype_val)
  let r (z : Base τ) := ‖second K z - first K z‖
  have ne : (univ : Set (Base τ)).Nonempty :=
    ⟨bottom ⟨τ,le_rfl,by linarith⟩,mem_univ _⟩
  obtain ⟨z,_,lo⟩ := isCompact_univ.exists_isMinOn ne (cw.sub ca).norm.continuousOn
  have hz : 0 < r z := norm_pos_iff.mpr (secant_nonzero K ht z)
  have t : Tendsto (fun m => |p m| * diam (range K.curve)) atTop (𝓝 0) := by
    simpa using hp.abs.mul_const (diam (range K.curve))
  refine ⟨r z / 2,half_pos hz,?_⟩
  filter_upwards [t.eventually_lt_const (half_pos hz)] with m hm x
  let v := vertices K 0 x
  have low : r z ≤ ‖v 2 - v 0‖ := lo (mem_univ x.1)
  have close : ‖p m • (v 3 - v 2)‖ < r z / 2 := by
    rw [norm_smul, Real.norm_eq_abs,← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (knot_compact K).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩) (abs_nonneg _)) hm
  have eq : longitudinal (v 0) (v 2) (v 3) (p m) - p m • (v 3 - v 2) = v 2 - v 0 := by
    unfold longitudinal
    module
  rw [← eq] at low
  have span := low.trans (norm_sub_le _ _)
  change r z / 2 ≤ ‖longitudinal (v 0) (v 2) (v 3) (p m)‖
  linarith only [span,close]

variable {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem longitudinal_bound :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ n k, ∀ z : (A.test m n k).S,
      let v := ((A.test m n k).base z).val
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (A.p m)‖ := by
  obtain ⟨d,hd,bound⟩ := axis_bound K (A.R 0).ht A.control.pos.1 A.p_zero
  refine ⟨d,hd,?_⟩
  filter_upwards [bound] with m hm n k z
  have h := hm (atZero A.control.toSeries (cell m n k) z)
  dsimp only at h
  rw [atZero_vertices] at h
  exact h

private theorem denom_bound (z : (A.test m n k).S) :
    let v := ((A.test m n k).base z).val
    max (A.R 0).c ‖v 2 - v 0‖ ∈ Icc (A.R 0).c (max (A.R 0).c (diam (range K.curve))) := by
  refine ⟨le_max_left _ _,max_le_max le_rfl ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩

theorem mark_bound (z : (A.test m n k).S) (i : Bool) :
    A.mark z i ∈ Icc (A.R 0).ρ (lastStation K) := by
  obtain ⟨_,_,_,hr,hs,_,_,pr,ps⟩ := z.property
  have rho := (A.control.common (cell m n k)).2.2.1
  have iso := secant_isometry K (A.test m n k).ht z.val.1.1
  have mem := secant_mem K z.val.1.1
  cases i
  · exact ⟨rho.ge.trans (counted_ge iso mem hr.1 pr),hr.2⟩
  exact ⟨rho.ge.trans (counted_ge iso mem hs.1 ps),hs.2⟩

theorem factor_bound (z : (A.test m n k).S) (i : Bool) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) ∈ Icc (1 + A.margin) A.upper := by
  have h := mark_bound A z i
  have pos := A.control.pos.2.2.1.le.trans h.1
  have den := denom_bound A z
  exact ⟨add_le_add le_rfl (div_le_div₀ pos ((min_le_left _ _).trans h.1)
    ((A.R 0).hc.trans_le den.1) den.2),
    add_le_add le_rfl (div_le_div₀ (pos.trans h.2) h.2 (A.R 0).hc den.1)⟩

theorem factor_gap_of_sub (z : (A.test m n k).S) {r s : ℝ} (h : (A.R 0).σ ≤ s-r) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) r + A.margin ≤
      stationFactor (A.R 0).c (v 0) (v 2) s := by
  have den := denom_bound A z
  dsimp only [stationFactor]
  rw [add_comm _ A.margin,← le_sub_iff_add_le,add_sub_add_left_eq_sub,← sub_div]
  exact div_le_div₀ (A.control.pos.2.1.le.trans h) ((min_le_right _ _).trans h)
    ((A.R 0).hc.trans_le den.1) den.2

theorem factor_gap (z : (A.test m n k).S) (i : Bool) (lt : A.mark z i < A.mark z (!i)) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) + A.margin ≤
      stationFactor (A.R 0).c (v 0) (v 2) (A.mark z (!i)) := by
  apply factor_gap_of_sub A z
  rw [← abs_of_pos (sub_pos.mpr lt)]
  have sep : (A.R 0).σ ≤ |A.mark z false - A.mark z true| :=
    (A.control.common (cell m n k)).2.1.ge.trans z.property.2.2.1
  cases i
  · rw [abs_sub_comm]
    exact sep
  exact sep

end
end Tame.Ray.Box.ScaleArray.Sweep
