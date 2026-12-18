module

public import CylinderShell

@[expose] public section

/-! Local coordinate changes in three real variables. -/
namespace Tame.Cylinder
open Set Filter Topology
noncomputable section

def GoodAt (x : Total) (f : Total → Total) : Prop :=
  ∃ H : Total ≃ₜ Total, PreservesRound (realize H) ∧ H =ᶠ[𝓝 x] f

namespace GoodAt
variable {x : Total} {f g : Total → Total}

theorem comp (hg : GoodAt (f x) g) (hf : GoodAt x f) : GoodAt x (g ∘ f) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  refine ⟨F.trans G,by rw [realize_trans]; exact hF.comp hG,?_⟩
  have eq : F x = f x := eF.self_of_nhds
  rw [← eq] at eG
  filter_upwards [eF,eG.comp_tendsto (F.continuous.tendsto x)] with y hy ey
  exact ey.trans (congrArg g hy)

theorem congr (hf : GoodAt x f) (e : f =ᶠ[𝓝 x] g) : GoodAt x g := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨F,hF,eF.trans e⟩

theorem linear (x : Total) (A : Total ≃L[ℝ] Total) : GoodAt x A :=
  ⟨A.toHomeomorph,realize_linear A,EventuallyEq.rfl⟩

theorem affine_germ (H : Total ≃ₜ Total) (a : Total)
    (A : Total ≃L[ℝ] Total) (b : Total) (e : H =ᶠ[𝓝 a] fun y => A y + b) :
    PreservesRound (realize H) := by
  refine PreservesRound.affine_patch _ (coord.symm a) (coord.trans (A.trans coord.symm))
    (coord.symm b) ?_
  have eq : Tendsto coord (𝓝 (coord.symm a)) (𝓝 a) := by
    simpa using coord.continuous.tendsto (coord.symm a)
  filter_upwards [e.comp_tendsto eq] with p ep
  exact (congrArg coord.symm ep).trans (map_add coord.symm _ _)

def scaleAxis (a : ℝ) (h : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 a h)).toContinuousLinearEquiv

def Tail (F : ℝ ≃ₜ ℝ) := ∃ a b B : ℝ, a ≠ 0 ∧ ∀ t > B, F t = a * t + b

theorem pair (x : Total) {F G : ℝ ≃ₜ ℝ} (hf : Tail F) (hg : Tail G) :
    GoodAt x (fun p => ((F p.1.1,G p.1.2),p.2)) := by
  obtain ⟨a,b,B,ha,hF⟩ := hf
  obtain ⟨c,d,D,hc,hG⟩ := hg
  let H := (F.prodCongr G).prodCongr (Homeomorph.refl ℝ)
  let A := ((scaleAxis a ha).prodCongr (scaleAxis c hc)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)
  let y : Total := ((B+1,D+1),0)
  refine ⟨H,affine_germ H y A ((b,d),0) ?_,EventuallyEq.rfl⟩
  filter_upwards [(continuous_fst.fst.tendsto y).eventually_const_lt (lt_add_one B),
    (continuous_fst.snd.tendsto y).eventually_const_lt (lt_add_one D)] with p hp kp
  exact Prod.ext (Prod.ext (hF _ hp) (hG _ kp)) (add_zero p.2).symm

theorem translate (x b : Total) : GoodAt x (fun p => p + b) :=
  ⟨Homeomorph.addRight b,affine_germ _ 0 (ContinuousLinearEquiv.refl ℝ Total) b
    EventuallyEq.rfl,EventuallyEq.rfl⟩

theorem radial (x : Total) (pos : 0 < x.1.1) :
    GoodAt x (fun p => ((p.1.1,p.1.1 * p.1.2),p.2)) := by
  let d := x.1.1 / 2
  have dp : 0 < d := half_pos pos
  let a (p : Total) := max d p.1.1
  have ca : Continuous a := continuous_const.max continuous_fst.fst
  have na (p) : a p ≠ 0 := (lt_of_lt_of_le dp (le_max_left _ _)).ne'
  let F : Total ≃ₜ Total := {
    toFun p := ((p.1.1,a p * p.1.2),p.2)
    invFun p := ((p.1.1,(a p)⁻¹ * p.1.2),p.2)
    left_inv p := Prod.ext (Prod.ext rfl (inv_mul_cancel_left₀ (na p) _)) rfl
    right_inv p := Prod.ext (Prod.ext rfl (mul_inv_cancel_left₀ (na p) _)) rfl
    continuous_toFun := (continuous_fst.fst.prodMk (ca.mul continuous_fst.snd)).prodMk continuous_snd
    continuous_invFun := (continuous_fst.fst.prodMk
      ((ca.inv₀ na).mul continuous_fst.snd)).prodMk continuous_snd }
  let I := ContinuousLinearEquiv.refl ℝ ℝ
  let A := (I.prodCongr (scaleAxis d dp.ne')).prodCongr I
  refine ⟨F,affine_germ F 0 A 0 ?_,?_⟩
  · have h : (0:Total).1.1 < d := dp
    filter_upwards [(continuous_fst.fst.tendsto (0:Total)).eventually_lt_const h] with p hp
    rw [add_zero]
    exact Prod.ext (Prod.ext rfl (congrArg (· * p.1.2) (max_eq_left hp.le))) rfl
  · filter_upwards [(continuous_fst.fst.tendsto x).eventually_const_lt (half_lt_self pos)] with p hp
    exact Prod.ext (Prod.ext rfl (congrArg (· * p.1.2) (max_eq_right hp.le))) rfl

end GoodAt
end
end Tame.Cylinder
