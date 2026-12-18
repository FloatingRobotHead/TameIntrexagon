module

public import AuxAmbientRegular
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Rescaling a coordinate change at infinity

For a displacement of sublinear growth the blow-down of the entire
homeomorphism tends locally uniformly to the identity. The same growth
bound follows for the inverse. The rescaling therefore gives an actual
ambient isotopy, valid for every subset simultaneously.
-/
namespace Tame
open Filter Topology Set
noncomputable section

/-- An additive bound at any prescribed positive slope. -/
def SublinearDrift (H : Space ≃ₜ Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x : Space, ‖H x - x‖ ≤ B + ε * ‖x‖

namespace SublinearDrift
variable {H : Space ≃ₜ Space}

theorem of_bounded {B : ℝ} (hb : ∀ x : Space, ‖H x - x‖ ≤ B) : SublinearDrift H :=
  fun _ he => ⟨B,fun x => (hb x).trans (le_add_of_nonneg_right (mul_nonneg he.le (norm_nonneg x)))⟩

theorem symm (h : SublinearDrift H) : SublinearDrift H.symm := by
  intro ε he
  have pos : 0 < 1 + ε := by positivity
  obtain ⟨B,hB⟩ := h (ε/(1+ε)) (div_pos he pos)
  refine ⟨(1+ε)*B,fun x => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hB (H.symm x)) pos.le
  rw [H.apply_symm_apply,norm_sub_rev,mul_add,←mul_assoc,mul_div_cancel₀ _ pos.ne'] at h₁
  have h₂ : ‖H.symm x‖ ≤ ‖H.symm x - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (H.symm x - x) x
  linear_combination h₁ + ε * h₂

private def shrink (H : Space ≃ₜ Space) (t : Time) (x : Space) :=
  x + t.val • (H (t.val⁻¹ • x) - t.val⁻¹ • x)

private theorem shrink_zero (x : Space) : shrink H 0 x = x := by simp [shrink]
private theorem shrink_one (x : Space) : shrink H 1 x = H x := by simp [shrink]

private theorem shrink_ne {t : Time} (ht : t.val ≠ 0) (x : Space) :
    shrink H t x = t.val • H (t.val⁻¹ • x) := by
  rw [shrink,smul_sub,smul_inv_smul₀ ht,add_sub_cancel]

private theorem shrink_comp (t : Time) (x : Space) :
    shrink H.symm t (shrink H t x) = x := by
  by_cases ht : t.val = 0
  · have eq : t = 0 := Subtype.ext ht
    rw [eq,shrink_zero,shrink_zero]
  rw [shrink_ne ht,shrink_ne ht,inv_smul_smul₀ ht,H.symm_apply_apply,smul_inv_smul₀ ht]

private theorem shrink_cont (h : SublinearDrift H) :
    Continuous (fun p : Time × Space => shrink H p.1 p.2) := by
  let D := fun p : Time × Space =>
    p.1.val • (H (p.1.val⁻¹ • p.2) - p.1.val⁻¹ • p.2)
  suffices c : Continuous D from continuous_snd.add c
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun z : Time × Space => z.1.val) := continuous_fst.subtype_val
  by_cases ht : p.1.val = 0
  · have dp : D p = 0 := by simp [D,ht]
    rw [ContinuousAt,dp]
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let r := ε / (‖p.2‖+1)
    have hr : 0 < r := by unfold r; positivity
    have bound : r * ‖p.2‖ < ε := by
      have eq : r * (‖p.2‖+1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [eq,hr]
    obtain ⟨B,hB⟩ := h r hr
    have c : Continuous (fun z : Time × Space => z.1.val * B + r * ‖z.2‖) :=
      (ct.mul continuous_const).add (continuous_const.mul continuous_snd.norm)
    have lt : p.1.val * B + r * ‖p.2‖ < ε := by simpa only [ht,zero_mul,zero_add]
    filter_upwards [(c.tendsto p).eventually_lt_const lt] with z hz
    rw [dist_zero_right]
    by_cases zt : z.1.val = 0
    · simpa [D,zt]
    apply lt_of_le_of_lt _ hz
    unfold D
    rw [norm_smul,Real.norm_of_nonneg z.1.property.1]
    have le := mul_le_mul_of_nonneg_left (hB (z.1.val⁻¹ • z.2)) z.1.property.1
    rw [norm_smul,norm_inv,Real.norm_of_nonneg z.1.property.1,mul_add,
      mul_left_comm z.1.val r,←mul_assoc z.1.val,mul_inv_cancel₀ zt,one_mul] at le
    exact le
  have co := (ct.continuousAt.inv₀ ht).smul
    (show ContinuousAt (fun p : Time × Space => p.2) p from continuous_snd.continuousAt)
  exact ct.continuousAt.smul ((H.continuous.continuousAt.comp co).sub co)

theorem isotopy (h : SublinearDrift H) (S : Set Space) :
    AmbientIsotopic S (H '' S) := by
  let G (t : Time) : Space ≃ₜ Space :=
    { toFun := shrink H t
      invFun := shrink H.symm t
      left_inv := shrink_comp t
      right_inv := shrink_comp (H := H.symm) t
      continuous_toFun := by
        have hh := (shrink_cont h).comp (show Continuous (fun x : Space => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh
      continuous_invFun := by
        have hh := (shrink_cont h.symm).comp (show Continuous (fun x : Space => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh }
  exact ⟨G,shrink_cont h,shrink_cont h.symm,shrink_zero,image_congr fun x _ => shrink_one x⟩

theorem preserves (h : SublinearDrift H) : PreservesRound H :=
  (h.isotopy roundCircle).symm

end SublinearDrift
end
end Tame
