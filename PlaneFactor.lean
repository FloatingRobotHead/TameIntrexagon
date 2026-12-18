module

public import PhaseEdges
public import PlaneFiniteApprox

@[expose] public section

/-!
# Factoring circle coordinates through a plane map with finite zero set

Interpolation stays away from zero because the approximation error is
smaller than the length of the positively rescaled unit vector. Lifting
the change of argument along that interpolation gives a real correction.
-/
namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

private theorem close_segment {z w : ℂ} (unit : ‖w‖ = 1) {r : ℝ}
    (near : ‖z - r • w‖ < r) (t : unitInterval) :
    (1-t.val) • z + t.val • w ≠ 0 := by
  intro eq
  have u : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  have v := t.property.1
  have nz : 0 < r := (norm_nonneg _).trans_lt near
  have k : 0 ≤ (1 - t.val) * r + t.val := add_nonneg (mul_nonneg u nz.le) v
  have e : ((1-t.val)*r+t.val) • w = -((1-t.val) • (z-r • w)) := by
    rw [add_smul,mul_smul,smul_sub,eq_neg_of_add_eq_zero_left eq]
    abel
  have n := congrArg norm e
  rw [norm_smul_of_nonneg k,unit,mul_one,norm_neg,norm_smul_of_nonneg u] at n
  rcases u.eq_or_lt with a|a
  · rw [← a,zero_mul,zero_mul,zero_add] at n
    linarith
  linarith only [n,v,mul_lt_mul_of_pos_left near a]

private theorem arg_angleMap (x : 𝕋) : arg (angleMap x : ℂ) = x := by
  rw [arg,dif_pos (angleMap x).coe_ne_zero,Homeomorph.symm_apply_eq]
  apply Circle.ext
  change ‖(angleMap x : ℂ)‖⁻¹ • (angleMap x : ℂ) = (angleMap x : ℂ)
  rw [Circle.norm_coe,inv_one,one_smul]

private theorem correct_argument {X : Type} [TopologicalSpace X]
    (f : C(X,𝕋)) (F : X → ℂ) (cf : Continuous F)
    (near : ∀ x, ∃ r : ℝ, ‖F x - r • (angleMap (f x) : ℂ)‖ < r) :
    (∀ x, F x ≠ 0) ∧ ∃ g : C(X,ℝ), ∀ x, f x = (g x : 𝕋) + arg (F x) := by
  let S (p : unitInterval × X) := (1-p.1.val) • F p.2 + p.1.val • (angleMap (f p.2) : ℂ)
  have cs : Continuous S :=
    ((continuous_const.sub continuous_fst.subtype_val).smul (cf.comp continuous_snd)).add
      (continuous_fst.subtype_val.smul
        (angleMap.continuous.subtype_val.comp (f.continuous.comp continuous_snd)))
  have nz (p : unitInterval × X) : S p ≠ 0 := by
    obtain ⟨r,h⟩ := near p.2
    exact close_segment (Circle.norm_coe _) h p.1
  have nf (x : X) : F x ≠ 0 := by simpa [S] using nz (0,x)
  let H : C(unitInterval × X,𝕋) := ⟨fun p => arg (S p) - arg (F p.2),
    (arg_cont cs nz).sub ((arg_cont cf nf).comp continuous_snd)⟩
  let z := ContinuousMap.const X (0:ℝ)
  have zero (x : X) : H (0,x) = (z x : 𝕋) := by
    change arg (S (0,x)) - arg (F x) = ((0:ℝ) : 𝕋)
    simp [S]
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let G := cov.liftHomotopy H z zero
  refine ⟨nf,⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro x
  have e : (G (1,x) : 𝕋) = arg (S (1,x)) - arg (F x) :=
    congrFun (cov.liftHomotopy_lifts H z zero) (1,x)
  change f x = (G (1,x) : 𝕋) + arg (F x)
  simp [e,S,arg_angleMap]

private theorem plane_bound (z : ℂ) : ‖z‖ ≤ 2 * ‖Complex.equivRealProdCLM z‖ := by
  change ‖z‖ ≤ 2 * max ‖z.re‖ ‖z.im‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem plane_factor {K : Set P} (cp : IsCompact K) (f : C(↥K,𝕋)) :
    ∃ F : P → ℂ, Continuous F ∧ {x | F x = 0}.Finite ∧
      (∀ x : K, F x ≠ 0) ∧ ∃ g : C(↥K,ℝ), ∀ x : K, f x = (g x : 𝕋) + arg (F x) := by
  let j := Complex.equivRealProdCLM
  let h : C(↥K,P) := ⟨fun x => j (angleMap (f x) : ℂ),
    j.continuous.comp (angleMap.continuous.subtype_val.comp f.continuous)⟩
  obtain ⟨A,cA,fin,ap⟩ := plane_finite_approx cp h (show (0:ℝ) < 1/8 by norm_num)
  let F := j.symm ∘ A
  have cf : Continuous F := j.symm.continuous.comp cA
  refine ⟨F,cf,fin.subset ?_,correct_argument f (fun x => F x.val)
    (cf.comp continuous_subtype_val) ?_⟩
  · intro x hx
    exact j.symm.injective (hx.trans (map_zero j.symm).symm)
  intro x
  obtain ⟨r,pos,err⟩ := ap x
  refine ⟨r,(plane_bound _).trans_lt ?_⟩
  change 2*‖j (j.symm (A x) - r • (angleMap (f x) : ℂ))‖ < r
  rw [map_sub,map_smul,j.apply_symm_apply]
  change 2 * ‖A x - r • h x‖ < r
  linarith

end
end Tame
