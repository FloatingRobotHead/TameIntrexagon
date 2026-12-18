module

public import RankFrame

@[expose] public section

/-! The two unperturbed model points, and the common parametrization of
both ray intervals by unit time. -/
namespace Tame.Ray.Box
open Set Lift Split
noncomputable section

def nominal (c μ : ℝ) (κ : Time) (i : Bool) (v : Fin 4 → Space) (r : ℝ) : Model.Point :=
  if i then Model.D μ κ.val (station c (v 0) (v 1) (v 2) κ.val r)
  else Model.V μ κ.val (station c (v 0) (v 1) (v 2) (1-κ.val) r)

theorem continuous_nominal {c : ℝ} (hc : 0 < c) (μ : ℝ) (κ : Time) (i : Bool) :
    Continuous (fun z : (Fin 4 → Space) × ℝ => nominal c μ κ i z.1 z.2) := by
  have hv (j : Fin 4) : Continuous (fun z : (Fin 4 → Space) × ℝ => z.1 j) :=
    (continuous_apply j).comp continuous_fst
  have st (k : ℝ) : Continuous (fun z : (Fin 4 → Space) × ℝ =>
      station c (z.1 0) (z.1 1) (z.1 2) k z.2) :=
    continuous_const.add (continuous_snd.div
      (continuous_const.max (vector_cont (hv 0) (hv 1) (hv 2) continuous_const).norm)
      (fun _ => (lt_of_lt_of_le hc (le_max_left _ _)).ne'))
  cases i
  · have v : Continuous (Model.V μ κ.val) := by unfold Model.V Model.ξ; fun_prop
    exact v.comp (st (1-κ.val))
  · have d : Continuous (Model.D μ κ.val) := by unfold Model.D Model.ξ; fun_prop
    exact d.comp (st κ.val)

def rescale (K : Knot) (r : ℝ) : Time :=
  ⟨max 0 (min 1 (r / lastStation K)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_rescale (K : Knot) : Continuous (rescale K) :=
  (continuous_const.max (continuous_const.min (continuous_id.div_const _))).subtype_mk _

theorem rescale_spec (K : Knot) {r : ℝ} (hr : r ∈ Icc 0 (lastStation K)) :
    (rescale K r).val * lastStation K = r := by
  have hl : 0 < lastStation K := by
    unfold lastStation
    linarith [Metric.diam_nonneg (s := range K.curve)]
  dsimp only [rescale]
  rw [min_eq_right ((div_le_one hl).mpr hr.2), max_eq_right (div_nonneg hr.1 hl.le),
    div_mul_cancel₀ _ hl.ne']

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {σ c p μ r s : ℝ}
    {κ a b : Time} {E : Errors τ} {x : FrameBase τ}

theorem nominal_red (R : Realized K hw hs σ c p μ κ E x a b r s) :
    evalFrame (vertices K w x) p (nominal c μ κ false (vertices K w x) r + E false x r) =
      K.curve (orderedTimes hw hs x a b 2) := R.fit.red

theorem nominal_blue (R : Realized K hw hs σ c p μ κ E x a b r s) :
    evalFrame (vertices K w x) p (nominal c μ κ true (vertices K w x) s + E true x s) =
      K.curve (orderedTimes hw hs x a b 5) := R.fit.blue

end
end Tame.Ray.Box
