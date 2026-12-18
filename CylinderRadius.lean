module

public import CylinderPolar

@[expose] public section

/-! The radius in the second polar plane and the precise image of the
double polar chart with zero offsets. -/
namespace Tame.Cylinder
open AnnulusPolar
noncomputable section

def radius (x : Space) := ‖(Real.log ‖(coord x).1‖, (coord x).2)‖

theorem tube_radius (u : AddCircle (1:ℝ) → ℝ × ℝ) (nu : ∀ t, ‖u t‖ = 1)
    (A : ℝ) (p : Base) :
    (coord (tube u 0 A 0 p)).1 ≠ 0 ∧ radius (tube u 0 A 0 p) = Real.exp (A * p.2) := by
  let v := Real.exp (A*p.2) • u p.1.2
  have eq : coord (tube u 0 A 0 p) = (Real.exp v.1 • u p.1.1,v.2) := by
    unfold tube
    rw [add_zero,show ((0:ℝ),(0:ℝ)) = (0 : ℝ × ℝ) from rfl,zero_add]
    exact coord.apply_symm_apply _
  have norm (s : ℝ) (t) : ‖Real.exp s • u t‖ = Real.exp s := by
    rw [norm_smul_of_nonneg (Real.exp_pos _).le,nu,mul_one]
  rw [radius,eq]
  refine ⟨norm_ne_zero_iff.mp ((norm _ _).trans_ne (Real.exp_pos _).ne'),?_⟩
  change ‖(Real.log ‖Real.exp v.1 • u p.1.1‖, v.2)‖ = _
  rw [norm,Real.log_exp,Prod.mk.eta]
  exact norm _ _

theorem tube_surj (u : AddCircle (1:ℝ) → ℝ × ℝ)
    (su : ∀ v : ℝ × ℝ, ‖v‖ = 1 → ∃ t, u t = v) (A : ℝ) (nz : A ≠ 0)
    (x : Space) (hx : (coord x).1 ≠ 0) (hr : 0 < radius x) :
    ∃ p : Base, tube u 0 A 0 p = x := by
  have radial (v : ℝ × ℝ) (nv : v ≠ 0) : ∃ t, Real.exp (Real.log ‖v‖) • u t = v := by
    obtain ⟨t,ht⟩ := su _ (direction_norm nv)
    exact ⟨t,by rw [ht,Real.exp_log (norm_pos_iff.mpr nv),direction,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr nv)]⟩
  let v := (Real.log ‖(coord x).1‖,(coord x).2)
  obtain ⟨a,ha⟩ := radial _ hx
  obtain ⟨b,hb⟩ := radial v (norm_pos_iff.mp hr)
  refine ⟨((a,b),Real.log ‖v‖ / A),?_⟩
  change coord.symm (let q := (0 : ℝ × ℝ) + Real.exp (A * (Real.log ‖v‖ / A) + 0) • u b
                    (Real.exp q.1 • u a,q.2)) = x
  rw [mul_div_cancel₀ _ nz,add_zero,zero_add,hb]
  change coord.symm (Real.exp (Real.log ‖(coord x).1‖) • u a,(coord x).2) = x
  rw [ha,Prod.mk.eta,coord.symm_apply_apply]

end
end Tame.Cylinder
