module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Polar coordinates for a square annulus

The radial coordinate uses the maximum norm on the plane. The angular
coordinate uses the Euclidean norm after passage to the complex plane.
Normalizing in each space separately accounts for the change of norm.
-/
namespace Tame
open Set Metric
noncomputable section

namespace AnnulusPolar
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def direction (x : V) := ‖x‖⁻¹ • x

theorem direction_norm {x : V} (nx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]

theorem direction_smul {t : ℝ} (ht : 0 < t) (x : V) :
    direction (t • x) = direction x := by
  rw [direction,norm_smul_of_nonneg ht.le,mul_inv,mul_comm, mul_smul,
    inv_smul_smul₀ ht.ne',direction]

theorem direction_cont {X : Type*} [TopologicalSpace X] {f : X → V}
    (c : Continuous f) (nz : ∀ x, f x ≠ 0) : Continuous (fun x => direction (f x)) :=
  (c.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul c

theorem direction_back {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {x : V} (nx : x ≠ 0) :
    direction (e.symm (direction (e x))) = direction x := by
  have nz := (map_ne_zero_iff e e.injective).mpr nx
  rw [show direction (e x) = ‖e x‖⁻¹ • e x from rfl,map_smul,e.symm_apply_apply,
    direction_smul (inv_pos.mpr (norm_pos_iff.mpr nz))]

end AnnulusPolar
open AnnulusPolar

theorem annulus_polar (c : ℝ × ℝ) {r R : ℝ} (hr : 0 < r) (_lt : r < R) :
    Nonempty ({x : ℝ × ℝ | r < dist x c ∧ dist x c < R} ≃ₜ
      AddCircle (1:ℝ) × Ioo r R) := by
  let A := {x : ℝ × ℝ | r < dist x c ∧ dist x c < R}
  let B := Circle × Ioo r R
  let e := Complex.equivRealProdCLM.symm
  have nz (x : A) : x.val - c ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (hr.trans x.property.1))
  have ne (x : A) : e (x.val - c) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (nz x)
  have nv (y : B) : e.symm (y.1 : ℂ) ≠ 0 :=
    (map_ne_zero_iff e.symm e.symm.injective).mpr (Circle.coe_ne_zero _)
  have pos (y : B) : 0 < y.2.val := hr.trans y.2.property.1
  let F (x : A) : B :=
    (⟨direction (e (x.val-c)),mem_sphere_zero_iff_norm.mpr (direction_norm (ne x))⟩,
      ⟨dist x.val c,x.property⟩)
  let g (y : B) := y.2.val • direction (e.symm (y.1 : ℂ)) + c
  have radius (y : B) : dist (g y) c = y.2.val := by
    unfold g
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul_of_nonneg (pos y).le,
      direction_norm (nv y),mul_one]
  let G (y : B) : A := ⟨g y,by
    change r < dist (g y) c ∧ dist (g y) c < R
    rw [radius]
    exact y.2.property⟩
  have left : Function.LeftInverse G F := by
    intro x
    apply Subtype.ext
    change dist x.val c • direction (e.symm (direction (e (x.val-c)))) + c = x.val
    rw [direction_back e (nz x),dist_eq_norm,direction,smul_inv_smul₀
      (norm_ne_zero_iff.mpr (nz x)),sub_add_cancel]
  have right : Function.RightInverse G F := by
    intro y
    refine Prod.ext (Circle.ext ?_) (Subtype.ext (radius y))
    change direction (e (g y - c)) = (y.1 : ℂ)
    unfold g
    rw [add_sub_cancel_right,map_smul,direction_smul (pos y)]
    refine (direction_back e.symm (Circle.coe_ne_zero y.1)).trans ?_
    rw [direction,Circle.norm_coe,inv_one,one_smul]
  have cf : Continuous F :=
    ((direction_cont (e.continuous.comp (continuous_subtype_val.sub continuous_const))
      ne).subtype_mk _).prodMk ((continuous_subtype_val.dist continuous_const).subtype_mk _)
  have cv : Continuous (fun y : B => (y.1 : ℂ)) := continuous_fst.subtype_val
  have cg : Continuous G :=
    ((continuous_snd.subtype_val.smul (direction_cont (e.symm.continuous.comp cv) nv)).add
      continuous_const).subtype_mk _
  let H : A ≃ₜ B := ⟨⟨F,G,left,right⟩,cf,cg⟩
  exact ⟨H.trans ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (Homeomorph.refl _))⟩

end
end Tame
