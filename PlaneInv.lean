module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Inversion in the maximum norm

We use 0 as the totalized value at the pole. Inversion is an involution,
continuous off that pole. Conjugating a homeomorphism fixing 0 extends
continuously at 0 by compactness of inverse images of closed balls.
-/
namespace Tame.PlaneInv
open Set Topology Filter Metric
noncomputable section
local notation "P" => (ℝ × ℝ)

def inv (x : P) : P := (‖x‖ ^ 2)⁻¹ • x

@[simp] theorem inv_zero : inv 0 = 0 := by simp [inv]

@[simp] theorem norm_inv (x : P) : ‖inv x‖ = ‖x‖⁻¹ := by
  by_cases h : x = 0
  · simp [h]
  rw [inv,norm_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have nz := norm_ne_zero_iff.mpr h
  field_simp

@[simp] theorem inv_inv (x : P) : inv (inv x) = x := by
  by_cases h : x = 0
  · simp [h]
  change (‖inv x‖ ^ 2)⁻¹ • inv x = x
  rw [norm_inv,inv_pow,_root_.inv_inv,inv,smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]

theorem involutive : Function.Involutive inv := inv_inv
theorem injective : Function.Injective inv := involutive.injective

@[simp] theorem inv_eq_zero {x : P} : inv x = 0 ↔ x = 0 :=
  ⟨fun h => injective (h.trans inv_zero.symm),fun h => h ▸ inv_zero⟩

theorem cont {x : P} (h : x ≠ 0) : ContinuousAt inv x :=
  ((continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).smul
    continuousAt_id

theorem cont_on {K : Set P} (h : 0 ∉ K) : ContinuousOn inv K :=
  fun _ hx => (cont (fun e => h (e ▸ hx))).continuousWithinAt

private theorem conj_cont (h : P ≃ₜ P) (h0 : h 0 = 0) :
    Continuous (fun x => inv (h (inv x))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases nz : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε ep
    obtain ⟨B,b⟩ := ((isCompact_closedBall (0:P) ε⁻¹).image h.symm.continuous).isBounded.subset_ball 0
    have bp : 0 < B := by
      have z : h.symm 0 ∈ ball 0 B := b (mem_image_of_mem _ (mem_closedBall_self (inv_pos.mpr ep).le))
      exact (dist_nonneg.trans_lt (mem_ball.mp z))
    refine ⟨B⁻¹,inv_pos.mpr bp,?_⟩
    intro y hy
    simp only [inv_zero,h0,dist_zero_right,norm_inv]
    by_cases yz : y = 0
    · simpa [yz,h0] using ep
    have big : ε⁻¹ < ‖h (inv y)‖ := by
      by_contra! small
      have m : inv y ∈ h.symm '' closedBall 0 ε⁻¹ :=
        ⟨h (inv y),by rwa [mem_closedBall,dist_zero_right],h.symm_apply_apply _⟩
      have l := b m
      rw [mem_ball,dist_zero_right,norm_inv] at l
      rw [dist_zero_right] at hy
      exact (not_lt_of_ge hy.le) ((inv_lt_comm₀ (norm_pos_iff.mpr yz) bp).mp l)
    exact (inv_lt_comm₀ ((inv_pos.mpr ep).trans big) ep).mpr big
  have ne : h (inv x) ≠ 0 :=
    fun eq => nz (inv_eq_zero.mp (h.injective (eq.trans h0.symm)))
  have ch : ContinuousAt (h ∘ inv) x := h.continuous.continuousAt.comp (cont nz)
  exact (cont ne).comp (f := h ∘ inv) ch

def conjugate (h : P ≃ₜ P) (h0 : h 0 = 0) : P ≃ₜ P where
  toFun x := inv (h (inv x))
  invFun x := inv (h.symm (inv x))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by exact conj_cont h h0
  continuous_invFun := by exact conj_cont h.symm (h.symm_apply_eq.mpr h0.symm)

theorem conjugate_apply (h : P ≃ₜ P) (h0 : h 0 = 0) (x : P) :
    conjugate h h0 x = inv (h (inv x)) := rfl

end
end Tame.PlaneInv
