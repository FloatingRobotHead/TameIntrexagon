module

public import Tame.Affine
public import Ambient
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Passing between the exterior and the inscribed-hexagon coordinates

The exterior argument uses nested products.  The trefoil statement uses
Euclidean triples.  The coordinate change respects the actual round circle.
A general change of ambient copy carries an isotopy to a conjugate isotopy.
The additional step for the target circle is isolated in PreservesRound.
-/
namespace Tame
open Set
open WeakSakuma (R3)
noncomputable section

def toR3L : Space ≃L[ℝ] R3 where
  toFun p := (p 0,p 1,p 2)
  invFun p := !₂[p.1,p.2.1,p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

abbrev toR3 := toR3L.toHomeomorph

@[simp] theorem toR3_apply (p : Space) : toR3 p = (p 0,p 1,p 2) := rfl

theorem toR3_round : toR3 '' roundCircle = WeakSakuma.roundCircle := by
  rw [roundCircle,← range_comp]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t,rfl⟩
  intro hx
  obtain ⟨n,h⟩ := WeakSakuma.Ambient.is_round.mp hx
  let z : ℂ := ⟨x.1,x.2.1⟩
  have nz : ‖z‖ = 1 := n
  have c := Complex.norm_mul_cos_arg z
  have s := Complex.norm_mul_sin_arg z
  rw [nz,one_mul] at c s
  exact ⟨z.arg,Prod.ext c (Prod.ext s h.symm)⟩

theorem ambient_toR3_iff (S T : Set Space) :
    WeakSakuma.AmbientIsotopic (toR3 '' S) (toR3 '' T) ↔ AmbientIsotopic S T := by
  constructor
  · rintro ⟨H,cf,ci,b,e⟩
    let J (t : Time) := (toR3.trans (H t)).trans toR3.symm
    refine ⟨J,toR3.symm.continuous.comp
      (cf.comp (continuous_fst.prodMk (toR3.continuous.comp continuous_snd))),
      toR3.symm.continuous.comp
      (ci.comp (continuous_fst.prodMk (toR3.continuous.comp continuous_snd))),?_,?_⟩
    · intro x
      change toR3.symm (H 0 (toR3 x)) = x
      rw [b,toR3.symm_apply_apply]
    · apply (Set.image_injective.mpr toR3.injective)
      rw [← e,image_image,image_image]
      exact image_congr fun _ _ => toR3.apply_symm_apply _
  rintro ⟨H,cf,ci,b,e⟩
  let J (t : Time) := (toR3.symm.trans (H t)).trans toR3
  refine ⟨J,toR3.continuous.comp
    (cf.comp (continuous_fst.prodMk (toR3.symm.continuous.comp continuous_snd))),
    toR3.continuous.comp
    (ci.comp (continuous_fst.prodMk (toR3.symm.continuous.comp continuous_snd))),?_,?_⟩
  · intro x
    change toR3 (H 0 (toR3.symm x)) = x
    exact (congrArg toR3 (b (toR3.symm x))).trans (toR3.apply_symm_apply x)
  · rw [← e,image_image,image_image]
    apply image_congr
    intro x _
    change toR3 (H 1 (toR3.symm (toR3 x))) = toR3 (H 1 x)
    rw [toR3.symm_apply_apply]

theorem isUnknot_of_toR3 {S : Set Space}
    (h : WeakSakuma.AmbientIsotopic (toR3 '' S) WeakSakuma.roundCircle) : IsUnknot S :=
  (ambient_toR3_iff S roundCircle).mp (by rwa [toR3_round])

def PreservesRound (H : Space ≃ₜ Space) : Prop := IsUnknot (H '' roundCircle)

namespace PreservesRound
variable {H J : Space ≃ₜ Space} {S : Set Space}

theorem push (he : PreservesRound H) (h : IsUnknot S) : IsUnknot (H '' S) :=
  (AmbientIsotopic.conjugate h H).trans he

theorem comp (he : PreservesRound H) (hj : PreservesRound J) : PreservesRound (H.trans J) := by
  have h := hj.push he
  rw [image_image] at h
  exact h

theorem symm (he : PreservesRound H) : PreservesRound H.symm := by
  have h := (AmbientIsotopic.conjugate he H.symm).symm
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h
  exact h

theorem pullback (he : PreservesRound H) (h : IsUnknot (H '' S)) : IsUnknot S := by
  have h' := he.symm.push h
  rw [image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
    image_id] at h'
  exact h'

theorem iff (he : PreservesRound H) : IsUnknot (H '' S) ↔ IsUnknot S :=
  ⟨he.pullback,he.push⟩

end PreservesRound
end
end Tame
