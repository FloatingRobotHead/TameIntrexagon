module

public import Tame.ChangedRay

@[expose] public section

/-!
# A uniform model for all counted split rays

A single positive angular parameter cannot in general handle a station
arbitrarily close to one while keeping the other fixed. Counted rays have
positive progress, so both distances are at least ρ. Since each starting
point belongs to the chord AU, the clipped denominator is bounded above
independently of the gap and of κ. This puts both stations in one compact
interval above one before choosing the model parameters.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

variable (K : Knot) {τ ρ δ ε : ℝ}

theorem vector_bound (z : Base τ) (h : Time) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ‖vector (first K z) (travel K (z,h)) (second K z) k‖ ≤ diam (range K.curve) := by
  have bd (x : Space) (hx : x ∈ range K.curve) :
      ‖second K z - x‖ ≤ diam (range K.curve) := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_, rfl⟩ hx
  have e : vector (first K z) (travel K (z,h)) (second K z) k =
      (1-k) • (second K z - first K z) + k • (second K z - travel K (z,h)) := by
    unfold vector
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (sub_nonneg.mpr hk.2), norm_smul_of_nonneg hk.1]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (bd (first K z) ⟨_, rfl⟩) (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left (bd (travel K (z,h)) ⟨_, rfl⟩) hk.1)).trans ?_
  exact le_of_eq (by ring)

/-- Uniform bounds on the station for either color at any counted hit. -/
theorem station_interval (ht : 0 < τ) (hd : 0 < δ)
    (z : Base τ) (h : Time) {k r : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc 0 (lastStation K)) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r) :
    station δ (first K z) (travel K (z,h)) (second K z) k r ∈
      Icc (1 + ρ / max δ (diam (range K.curve))) (1 + lastStation K / δ) := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr.1 g
  have den : 0 < max δ ‖vector (first K z) (travel K (z,h)) (second K z) k‖ :=
    hd.trans_le (le_max_left _ _)
  unfold station
  constructor
  · exact add_le_add le_rfl (div_le_div₀ hr.1 low den
      (max_le_max le_rfl (vector_bound K z h hk)))
  · exact add_le_add le_rfl (div_le_div₀ (hr.1.trans hr.2) hr.2 hd (le_max_left _ _))

/-- Parameters and an independent perturbation allowance valid on the full
station square. The bound on κ depends on the lower station, not the gap. -/
theorem small_sectors {a c : ℝ} (ha : 1 < a) (he : 0 < ε) :
    ∃ (p μ : ℝ) (κ : Time) (η : ℝ),
      p ∈ Ioo 0 ε ∧ μ ∈ Ioo 0 ε ∧ κ.val ∈ Ioo 0 (1/2) ∧ 0 < η ∧
      ∀ b ∈ Icc a c, ∀ d ∈ Icc a c, ∀ e f : Point, ‖e‖ < η → ‖f‖ < η →
        Sectors (changed p b d (V μ κ.val b + e) (D μ κ.val d + f)) := by
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min he (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨pe,ps⟩ := lt_min_iff.mp hp'
  let μ := p/4
  have hm : 0 < μ := by unfold μ; linarith
  have mp : 2*μ < p := by unfold μ; linarith
  have mp' : 2*μ < 1-p := by unfold μ; linarith
  obtain ⟨fa,fa'⟩ := bounds_frac ha
  let k := frac a / 8
  have kp : 0 < k := by unfold k; linarith
  have ks : k < 1/2 := by unfold k; linarith
  let κ : Time := ⟨k,kp.le,by linarith⟩
  have bound (b : ℝ) (ab : a ≤ b) : 4 * k < frac b := by
    apply lt_of_lt_of_le (show 4*k < frac a by unfold k; linarith)
    unfold frac
    rw [div_le_div_iff₀ (by linarith : 0 < a) (by linarith : 0 < b)]
    linarith
  obtain ⟨η,ηp,good⟩ := uniform_stability hp (by linarith) hm mp mp' kp
    (Icc a c ×ˢ Icc a c) (isCompact_Icc.prod isCompact_Icc)
    (fun q hq => ⟨ha.trans_le hq.1.1, ha.trans_le hq.2.1,
      bound _ hq.1.1, bound _ hq.2.1⟩)
  refine ⟨p,μ,κ,η,⟨hp,pe⟩,⟨hm,by linarith⟩,⟨kp,ks⟩,ηp,?_⟩
  intro b hb d hd e f ne nf
  apply good (b,d) ⟨hb,hd⟩ (e,f)
  rw [dist_zero_right, Prod.norm_def]
  exact max_lt ne nf

/-- The model parameters are chosen before the hits. The two stations
need not be ordered or distinct. -/
theorem small_model (ht : 0 < τ) (hrho : 0 < ρ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ (p μ : ℝ) (κ : Time) (η : ℝ),
      p ∈ Ioo 0 ε ∧ μ ∈ Ioo 0 ε ∧ κ.val ∈ Ioo 0 (1/2) ∧ 0 < η ∧
      ∀ (z : Base τ) (h : Time) (r s : ℝ),
      r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z s →
      ∀ e f : Point, ‖e‖ < η → ‖f‖ < η →
      let b := station δ (first K z) (travel K (z,h)) (second K z) (1-κ.val) r
      let d := station δ (first K z) (travel K (z,h)) (second K z) κ.val s
      1 < b ∧ 1 < d ∧ Sectors (changed p b d (V μ κ.val b + e) (D μ κ.val d + f)) := by
  have ha : 1 < 1 + ρ / max δ (diam (range K.curve)) :=
    lt_add_of_pos_right _ (div_pos hrho (hd.trans_le (le_max_left _ _)))
  obtain ⟨p,μ,κ,η,hp,hm,hk,ηp,good⟩ := small_sectors (c := 1 + lastStation K / δ) ha he
  refine ⟨p,μ,κ,η,hp,hm,hk,ηp,?_⟩
  intro z h r s hr hs g t e f ne nf
  have hb := station_interval K ht hd z h (k := 1-κ.val)
    ⟨sub_nonneg.mpr κ.property.2,sub_le_self _ κ.property.1⟩ hr g
  have hd' := station_interval K ht hd z h κ.property hs t
  exact ⟨ha.trans_le hb.1, ha.trans_le hd'.1, good _ hb _ hd' e f ne nf⟩

end
end Tame.Ray.Split
