module

public import CylinderPolarDef
public import AnnulusPolar

@[expose] public section

/-!
# Open embeddings of toroidal shells

The two polar maps use the same parametrization of the unit square.
Logarithmic radial coordinates allow both maps to be defined on the
whole cylinder. Each stage is an open embedding onto a punctured plane.
-/
namespace Tame.Cylinder
open Set Topology Metric AnnulusPolar
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)
local notation "P" => ℝ × ℝ

private def square : 𝕋 ≃ₜ sphere (0 : P) 1 := by
  let e := Complex.equivRealProdCLM
  have nz (x : Circle) : e (x : ℂ) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (Circle.coe_ne_zero _)
  have ne (v : sphere (0:P) 1) : v.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp v.property).trans_ne one_ne_zero)
  have nv (v : sphere (0:P) 1) : e.symm v.val ≠ 0 :=
    (map_ne_zero_iff e.symm e.symm.injective).mpr (ne v)
  let F (x : Circle) : sphere (0:P) 1 :=
    ⟨direction (e (x : ℂ)),mem_sphere_zero_iff_norm.mpr (direction_norm (nz x))⟩
  let G (v : sphere (0:P) 1) : Circle :=
    ⟨direction (e.symm v.val),mem_sphere_zero_iff_norm.mpr (direction_norm (nv v))⟩
  have cf : Continuous F :=
    (direction_cont (e.continuous.comp continuous_subtype_val) nz).subtype_mk _
  have cg : Continuous G :=
    (direction_cont (e.symm.continuous.comp continuous_subtype_val) nv).subtype_mk _
  refine (AddCircle.homeomorphCircle one_ne_zero).trans ⟨⟨F,G,?_,?_⟩,cf,cg⟩
  · intro x
    apply Circle.ext
    refine (direction_back e (Circle.coe_ne_zero x)).trans ?_
    rw [direction,Circle.norm_coe,inv_one,one_smul]
  intro v
  apply Subtype.ext
  refine (direction_back e.symm (ne v)).trans ?_
  rw [direction,mem_sphere_zero_iff_norm.mp v.property,inv_one,one_smul]

private theorem polar_open (h : 𝕋 ≃ₜ sphere (0 : P) 1) :
    IsOpenEmbedding (fun z : 𝕋 × ℝ => Real.exp z.2 • (h z.1).val) := by
  let A := ({0}ᶜ : Set P)
  have nz (x : A) : x.val ≠ 0 := x.property
  have len (z : 𝕋 × ℝ) : ‖Real.exp z.2 • (h z.1).val‖ = Real.exp z.2 := by
    rw [norm_smul_of_nonneg (Real.exp_pos _).le,mem_sphere_zero_iff_norm.mp (h z.1).property,
      mul_one]
  let F (z : 𝕋 × ℝ) : A :=
    ⟨Real.exp z.2 • (h z.1).val,norm_ne_zero_iff.mp ((len z).trans_ne (Real.exp_pos _).ne')⟩
  let d (x : A) : sphere (0:P) 1 :=
    ⟨direction x.val,mem_sphere_zero_iff_norm.mpr (direction_norm (nz x))⟩
  let G (x : A) := (h.symm (d x),Real.log ‖x.val‖)
  have left : Function.LeftInverse G F := by
    intro z
    have eq : d (F z) = h z.1 := by
      apply Subtype.ext
      refine (direction_smul (Real.exp_pos z.2) (h z.1).val).trans ?_
      rw [direction,mem_sphere_zero_iff_norm.mp (h z.1).property,inv_one,one_smul]
    exact Prod.ext ((congrArg h.symm eq).trans (h.symm_apply_apply _))
      ((congrArg Real.log (len z)).trans (Real.log_exp _))
  have right : Function.RightInverse G F := by
    intro x
    apply Subtype.ext
    change Real.exp (Real.log ‖x.val‖) • (h (h.symm (d x))).val = x.val
    rw [Real.exp_log (norm_pos_iff.mpr (nz x)),h.apply_symm_apply]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz x)) x.val
  have cf : Continuous F :=
    (continuous_snd.rexp.smul (h.continuous.comp continuous_fst).subtype_val).subtype_mk _
  have cd : Continuous d := (direction_cont continuous_subtype_val nz).subtype_mk _
  have cg : Continuous G := (h.symm.continuous.comp cd).prodMk
    (continuous_subtype_val.norm.log (fun x => norm_ne_zero_iff.mpr (nz x)))
  let H : (𝕋 × ℝ) ≃ₜ A := ⟨⟨F,G,left,right⟩,cf,cg⟩
  have op : IsOpen A := isClosed_singleton.isOpen_compl
  exact op.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

theorem polar_exists :
    ∃ u : 𝕋 → P, Continuous u ∧ Function.Injective u ∧ (∀ t, ‖u t‖ = 1) ∧
      (∀ v : P, ‖v‖ = 1 → ∃ t, u t = v) ∧
      ∀ c A B : ℝ, A ≠ 0 → IsOpenEmbedding (tube u c A B) := by
  refine ⟨fun t => (square t).val,square.continuous.subtype_val,
    fun _ _ h => square.injective (Subtype.ext h),
    fun t => mem_sphere_zero_iff_norm.mp (square t).property,?_,?_⟩
  · intro v hv
    obtain ⟨t,ht⟩ := square.surjective ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
    exact ⟨t,congrArg Subtype.val ht⟩
  intro c A B ha
  let line := (Homeomorph.mulLeft₀ A ha).trans (Homeomorph.addRight B)
  have inner := (Homeomorph.addLeft (c,(0:ℝ))).isOpenEmbedding.comp
    ((polar_open square).comp (IsOpenEmbedding.id.prodMap line.isOpenEmbedding))
  have first := (IsOpenEmbedding.id.prodMap inner).comp
    (Homeomorph.prodAssoc 𝕋 𝕋 ℝ).isOpenEmbedding
  have second := ((polar_open square).prodMap IsOpenEmbedding.id).comp
    (Homeomorph.prodAssoc 𝕋 ℝ ℝ).symm.isOpenEmbedding
  have result := coord.symm.toHomeomorph.isOpenEmbedding.comp (second.comp first)
  convert result using 1
  funext p
  rfl

end
end Tame.Cylinder
