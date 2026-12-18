module

public import PlanePole
public import RoundTransferLattice

@[expose] public section

/-! The horizontal rescaling and the vertical shear used for stereographic
projection both extend to ambient homeomorphisms preserving the unknot. -/
namespace Tame.Stereo
open Set Filter Topology Cylinder
noncomputable section
local notation "P" => (ℝ × ℝ)

def dilate (a : ℝ → ℝ) (ca : Continuous a) (pos : ∀ z, 0 < a z) :
    Total ≃ₜ Total where
  toFun x := (a x.2 • x.1,x.2)
  invFun x := ((a x.2)⁻¹ • x.1,x.2)
  left_inv _ := Prod.ext (inv_smul_smul₀ (pos _).ne' _) rfl
  right_inv _ := Prod.ext (smul_inv_smul₀ (pos _).ne' _) rfl
  continuous_toFun := ((ca.comp continuous_snd).smul continuous_fst).prodMk continuous_snd
  continuous_invFun := (((ca.inv₀ (fun z => (pos z).ne')).comp continuous_snd).smul
    continuous_fst).prodMk continuous_snd

theorem dilate_preserves (a : ℝ → ℝ) (ca : Continuous a) (pos : ∀ z, 0 < a z)
    (b : ℝ) (fixed : ∀ z > b, a z = 1) : PreservesRound (realize (dilate a ca pos)) := by
  let p : Space := coord.symm (0,b+1)
  have big : b < (coord p).2 := by unfold p; rw [coord.apply_symm_apply]; exact lt_add_one b
  apply PreservesRound.fixed_patch _ p
  filter_upwards [(coord.continuous.snd.tendsto p).eventually_const_lt big] with x hx
  change coord.symm (a (coord x).2 • (coord x).1,(coord x).2) = x
  rw [fixed _ hx,one_smul,Prod.mk.eta,coord.symm_apply_apply]

def lower (h : P → ℝ) (ch : Continuous h) (s : ℝ) : Total ≃ₜ Total where
  toFun x := (x.1,x.2 - s*h x.1)
  invFun x := (x.1,x.2 + s*h x.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (continuous_const.mul (ch.comp continuous_fst)))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (ch.comp continuous_fst)))

theorem lower_preserves (h : P → ℝ) (ch : Continuous h) :
    PreservesRound (realize (lower h ch 1)) := by
  let G (t : Time) := realize (lower h ch t.val)
  apply AmbientIsotopic.symm
  refine ⟨G,?_,?_,?_,rfl⟩
  · exact coord.symm.continuous.comp
      ((coord.continuous.comp continuous_snd).fst.prodMk
        ((coord.continuous.comp continuous_snd).snd.sub
          (continuous_fst.subtype_val.mul (ch.comp (coord.continuous.comp continuous_snd).fst))))
  · exact coord.symm.continuous.comp
      ((coord.continuous.comp continuous_snd).fst.prodMk
        ((coord.continuous.comp continuous_snd).snd.add
          (continuous_fst.subtype_val.mul (ch.comp (coord.continuous.comp continuous_snd).fst))))
  intro x
  change coord.symm ((coord x).1,(coord x).2 - 0*h (coord x).1) = x
  rw [zero_mul,sub_zero,Prod.mk.eta,coord.symm_apply_apply]

end
end Tame.Stereo
