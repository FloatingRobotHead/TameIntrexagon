module
public import Statement

/-!
# Oriented affine planes and finite point avoidance
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

structure PlaneTest where
  L : R3 →ₗ[ℝ] ℝ
  ne : L ≠ 0
  c : ℝ

namespace PlaneTest
def eval (p : PlaneTest) (x : R3) : ℝ := p.L x - p.c

theorem eval_cont (p : PlaneTest) : Continuous p.eval :=
  p.L.continuous_of_finiteDimensional.sub continuous_const

theorem eval_mix (p : PlaneTest) (x y : R3) {a b : ℝ} (h : a+b = 1) :
    p.eval (a • x + b • y) = a * p.eval x + b * p.eval y := by
  rw [eval,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval,eval]
  rw [show b = 1 - a by linarith]
  ring

theorem dense (p : PlaneTest) : Dense {x : R3 | p.eval x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨x,hx⟩
  by_cases h : p.eval x = 0
  · have dir : ∃ v, p.L v ≠ 0 := by
      by_contra! no
      exact p.ne (LinearMap.ext no)
    obtain ⟨v,hv⟩ := dir
    have near : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), x + r • v ∈ U := by
      have c : Continuous (fun r : ℝ => x + r • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact c.continuousWithinAt (op.mem_nhds (by simpa using hx))
    obtain ⟨r,hr,space⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      near).exists
    refine ⟨_,space,show p.eval (x+r • v) ≠ 0 from ?_⟩
    have eq : p.L x = p.c := sub_eq_zero.mp h
    rw [eval,map_add,map_smul,smul_eq_mul,eq,add_sub_cancel_left]
    exact mul_ne_zero hr.ne' hv
  exact ⟨x,hx,h⟩

theorem avoid {S : Set PlaneTest} (h : S.Finite) :
    Dense {x : R3 | ∀ p ∈ S, p.eval x ≠ 0} := by
  have all (R : Set PlaneTest) (hr : R.Finite) :
      Dense (⋂ p ∈ R, {x : R3 | p.eval x ≠ 0}) := by
    induction R,hr using Set.Finite.induction_on with
    | empty => rw [biInter_empty]; exact dense_univ
    | @insert p R _ _ ih =>
      rw [biInter_insert]
      exact p.dense.inter_of_isOpen_left ih (isOpen_ne_fun p.eval_cont continuous_const)
  exact (all S h).mono (fun _ m => mem_iInter₂.mp m)

end PlaneTest
end
end WeakSakuma
end
