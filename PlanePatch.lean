module

public import Tame.Stability

@[expose] public section

/-!
# A small circle in one plane

Only pairs of points in a single plane enter the difference estimate.
The linear maps A and B give coordinates for the plane and its model
image. No estimate on points off the plane is needed.
-/
namespace Tame
open Set
open scoped NNReal
noncomputable section

def PlanePatch (H : Space ≃ₜ Space) : Prop :=
  ∃ (A B : Space ≃L[ℝ] Space) (a : Space), ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Space, x 2 = a 2 → y 2 = a 2 →
      dist x a < r → dist y a < r →
      ‖H (A x) - H (A y) - B (x-y)‖ ≤ ε * dist x y

namespace PlanePatch

private theorem norm_one {x : Space} (hx : x ∈ roundCircle) :
    x 2 = 0 ∧ ‖x‖ = 1 := by
  obtain ⟨t,rfl⟩ := hx
  refine ⟨rfl,?_⟩
  have sq : ‖!₂[Real.cos t,Real.sin t,(0:ℝ)]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change ‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2 + ‖(0:ℝ)‖ ^ 2 = 1
    simpa only [Real.norm_eq_abs,sq_abs,zero_pow (by decide : 2 ≠ 0),add_zero]
      using Real.cos_sq_add_sin_sq t
  change ‖!₂[Real.cos t,Real.sin t,(0:ℝ)]‖ = 1
  exact (sq_eq_one_iff.mp sq).resolve_right (by intro h; have := norm_nonneg !₂[Real.cos t,Real.sin t,(0:ℝ)]; linarith)

theorem little_circle (a : Space) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set Space, IsUnknot S ∧ ∀ x ∈ S, x 2 = a 2 ∧ dist x a < r := by
  let q := r / 2
  have qp : 0 < q := half_pos hr
  let s (t : Time) : ℝ := 1 - t.val + t.val * q
  have pos (t : Time) : 0 < s t := by
    unfold s
    rcases t.property.1.eq_or_lt with h|h
    · simp [← h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h qp)
  have cs : Continuous s := by unfold s; fun_prop
  let f (t : Time) : Space ≃ₜ Space :=
    (Homeomorph.smulOfNeZero (s t) (pos t).ne').trans (Homeomorph.addLeft (t.val • a))
  refine ⟨(fun x : Space => a + q • x) '' roundCircle,
    AmbientIsotopic.symm ⟨f,?_,?_,?_,?_⟩,?_⟩
  · change Continuous (fun z : Time × Space => z.1.val • a + s z.1 • z.2)
    fun_prop
  · change Continuous (fun z : Time × Space => (s z.1)⁻¹ • (-(z.1.val • a) + z.2))
    exact ((cs.comp continuous_fst).inv₀ (fun z => (pos z.1).ne')).smul (by fun_prop)
  · intro x
    change (0:ℝ) • a + s 0 • x = x
    simp [s]
  · apply image_congr
    intro x _
    change (1:ℝ) • a + s 1 • x = a + q • x
    simp [s]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,n⟩ := norm_one hx
    constructor
    · change a 2 + q * x 2 = a 2
      rw [z,mul_zero,add_zero]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,n,Real.norm_eq_abs,abs_of_pos qp,mul_one]
    exact half_lt_self hr

theorem transfer_subset {H : Space ≃ₜ Space} {A B : Space ≃L[ℝ] Space}
    {S : Set Space} {L : ℝ≥0} (small : lipschitzExtensionConstant Space * L < 1)
    (lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖H (A x) - H (A y) - B (x-y)‖ ≤ (L:ℝ) * dist (B x) (B y)) :
    AmbientIsotopic (B '' S) (H '' (A '' S)) := by
  let d (x : Space) := H (A (B.symm x)) - x
  have hd : LipschitzOnWith L d (B '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm]
    simp only [d,B.symm_apply_apply]
    have eq : H (A x) - B x - (H (A y) - B y) = H (A x) - H (A y) - B (x-y) := by
      rw [map_sub]
      abel
    rw [eq]
    exact lip x hx y hy
  obtain ⟨g,hg,agree⟩ := hd.extend_finite_dimension
  have iso := small_displacement small hg (B '' S)
  refine iso.trans ?_
  suffices he : (fun x => x + g x) '' (B '' S) = H '' (A '' S) by
    rw [he]
    exact AmbientIsotopic.refl _
  rw [image_image,image_image]
  apply image_congr
  intro x hx
  rw [← agree (mem_image_of_mem _ hx)]
  simp [d]

theorem loop {H : Space ≃ₜ Space} (patch : PlanePatch H) :
    ∃ (A B : Space ≃L[ℝ] Space) (S : Set Space),
      IsUnknot S ∧ AmbientIsotopic (B '' S) (H '' (A '' S)) := by
  obtain ⟨A,B,a,local_est⟩ := patch
  let C := lipschitzExtensionConstant Space
  have hC : 0 < C+1 := by positivity
  let L := (C+1)⁻¹
  have pos : 0 < L := inv_pos.mpr hC
  have small : C * L < 1 :=
    (mul_lt_mul_of_pos_right (show C < C+1 by simp) pos).trans_eq (mul_inv_cancel₀ hC.ne')
  let D : ℝ := ‖B.symm.toContinuousLinearMap‖
  have dp : 0 < D+1 := by unfold D; positivity
  let ε := (L:ℝ) / (D+1)
  have ep : 0 < ε := div_pos (NNReal.coe_pos.mpr pos) dp
  obtain ⟨r,hr,est⟩ := local_est ε ep
  obtain ⟨S,unk,inBall⟩ := little_circle a hr
  refine ⟨A,B,S,unk,transfer_subset small ?_⟩
  intro x hx y hy
  have back : dist x y ≤ D * dist (B x) (B y) := by
    have h := B.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (B x) (B y)
    change dist (B.symm (B x)) (B.symm (B y)) ≤ D * dist (B x) (B y) at h
    rw [B.symm_apply_apply,B.symm_apply_apply] at h
    exact h
  apply (est x y (inBall x hx).1 (inBall y hy).1 (inBall x hx).2 (inBall y hy).2).trans
  have b : dist x y ≤ (D+1) * dist (B x) (B y) :=
    back.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  apply (mul_le_mul_of_nonneg_left b ep.le).trans
  rw [← mul_assoc,show ε * (D+1) = (L:ℝ) from div_mul_cancel₀ _ dp.ne']

end PlanePatch
end
end Tame
