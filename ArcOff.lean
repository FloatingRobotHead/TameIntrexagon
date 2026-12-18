module

public import Tame.Statement
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Transverse motion when the endpoint is off the axis

Subtract the station and transverse components of H so that the resulting
form vanishes on V−A and W−A while retaining its value on the normal.
The crossing relation then forces the form to vanish on Z−A.
-/
namespace Tame.Arc

theorem off {A V Z W n : Space} {H X F : Space →ₗ[ℝ] ℝ} {y β : ℝ}
    (b1 : β < 1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (fv : F (V-A) = 1) (xv : X (V-A) = 0) (xw : X (W-A) ≠ 0)
    (fn : F n = 0) (xn : X n = 0) (hn : H n = 1) :
    n ∉ Submodule.span ℝ {Z-A,W-A} := by
  let N := H - H (V-A) • F
  let M := N - (N (W-A) / X (W-A)) • X
  have nv : N (V-A) = 0 := by
    simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, fv, smul_eq_mul, mul_one, sub_self]
  have mv : M (V-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, nv, xv, smul_zero, sub_zero]
  have mw : M (W-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ xw, sub_self]
  have mn : M n = 1 := by
    simp only [M, N, LinearMap.sub_apply, LinearMap.smul_apply, hn, fn, xn, smul_zero, sub_zero]
  have rel : y • (V-A) = (1-β) • (Z-A) + β • (W-A) := by
    calc
      _ = (1-y) • A + y • V - A := by module
      _ = _ := by rw [cross]; module
  have mz : M (Z-A) = 0 := by
    have h := congrArg M rel
    rw [map_smul, mv, smul_zero, map_add, map_smul, map_smul, mw, smul_zero,
      add_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_pos.mpr b1).ne'
  have sub : Submodule.span ℝ {Z-A,W-A} ≤ M.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hw
    · exact mz
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact mw
  intro h
  exact one_ne_zero (mn.symm.trans (LinearMap.mem_ker.mp (sub h)))

end Tame.Arc
