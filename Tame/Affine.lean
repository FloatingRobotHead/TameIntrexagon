module

public import Tame.Stability
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! Affine transport, including both chiralities. Adapted from Fixed_Return:
AffineHexagonType and KnotAffineTransport. No analytic assumptions. -/


namespace Tame.AffineHexagon
open Matrix
open Set (Ico Ioi range)
noncomputable section
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private abbrev V := Fin 3 → ℝ
private noncomputable def reflect (m : Bool) : M := diagonal ![1,1,if m then -1 else 1]
private noncomputable def sign (x : ℝ) : ℝ := if x<0 then -1 else 1

private noncomputable def rotX (θ : ℝ) : M :=
  !![Real.cos θ,0,-Real.sin θ; 0,1,0; Real.sin θ,0,Real.cos θ]
private noncomputable def rotY (θ : ℝ) : M :=
  !![1,0,0; 0,Real.cos θ,-Real.sin θ; 0,Real.sin θ,Real.cos θ]

private theorem rotDet (θ : ℝ) : (rotX θ).det=1 ∧ (rotY θ).det=1 := by
  simp [rotX,rotY,Matrix.det_fin_three]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

private theorem rotCont : Continuous rotX ∧ Continuous rotY := by
  constructor <;> apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro j <;>
    fin_cases i <;> fin_cases j <;> simp [rotX,rotY] <;> fun_prop

private noncomputable def angle (x : ℝ) := if x<0 then Real.pi else 0

private theorem rotEnd (x : ℝ) : rotX (angle x)=diagonal ![sign x,1,sign x] ∧
    rotY (angle x)=diagonal ![1,sign x,sign x] := by
  by_cases h : x<0 <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotX,rotY,angle,sign,h,diagonal]

private noncomputable def deformable (A : M) : Prop :=
  ∃ (m : Bool) (F : Time → M), Continuous F ∧ F 0=reflect m ∧ F 1=A ∧ ∀ t, (F t).det≠0

private theorem diag_path (d : V) (det : (diagonal d).det≠0) : deformable (diagonal d) := by
  have nz (i : Fin 3) : d i≠0 := by
    intro z; apply det; rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) z
  let μ := sign (d 0)*sign (d 1)*sign (d 2)
  let diag (t : Time) := diagonal (fun i : Fin 3 => (1-(t:ℝ))+t*|d i|)
  let F (t : Time) := rotX (t*angle (d 0))*rotY (t*angle (d 1))*diagonal (![1,1,μ] : V)*diag t
  have cdiag : Continuous diag := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases e : i=j <;> simp [diag,diagonal,e] <;> fun_prop
  have scalePos (t : Time) (i : Fin 3) : 0<(1-(t:ℝ))+t*|d i| := by
    by_cases ht : (t : ℝ) = 1
    · simpa [ht] using abs_pos.mpr (nz i)
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht))
        (mul_nonneg t.property.1 (abs_nonneg _))
  have mus : μ=1 ∨ μ= -1 := by
    dsimp [μ,sign]; split_ifs <;> norm_num
  have μn : μ≠0 := mus.elim (fun e => by rw [e]; norm_num) (fun e => by rw [e]; norm_num)
  have μval : (if decide (μ<0) then (-1:ℝ) else 1)=μ := by rcases mus with h|h <;> rw [h] <;> norm_num
  refine ⟨decide (μ<0),F,?_,?_,?_,?_⟩
  · exact ((((rotCont.1.comp (continuous_subtype_val.mul continuous_const)).mul
      (rotCont.2.comp (continuous_subtype_val.mul continuous_const))).mul continuous_const).mul cdiag)
  · have rx : rotX 0=1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [rotX,Matrix.one_apply]
    have ry : rotY 0=1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [rotY,Matrix.one_apply]
    rcases mus with u|u <;> norm_num [F,diag,reflect,rx,ry,u]
  · simp only [F,diag,Set.Icc.coe_one,one_mul,sub_self,zero_add,
      (rotEnd (d 0)).1,(rotEnd (d 1)).2,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal; funext i
    have absSign (x : ℝ) : sign x*|x|=x := by by_cases h : x<0 <;> simp [sign,abs_of_neg,abs_of_nonneg,le_of_not_gt, *]
    have sq (x : ℝ) : sign x*sign x=1 := by dsimp [sign]; split_ifs <;> norm_num
    fin_cases i <;> simp [μ,absSign]
    convert absSign (d 2) using 1
    calc
      _ = (sign (d 0)*sign (d 0))*(sign (d 1)*sign (d 1))*(sign (d 2)*|d 2|) := by ring
      _ = _ := by rw [sq,sq]; ring
  · intro t; simp only [F,det_mul,(rotDet _).1,(rotDet _).2,one_mul,diag,det_diagonal]
    apply mul_ne_zero
    · simpa [Fin.prod_univ_three] using μn
    · exact (Finset.prod_pos fun i _ => scalePos t i).ne'

private theorem matrix_path (A : M) (det : A.det≠0) : deformable A := by
  apply diagonal_transvection_induction_of_det_ne_zero deformable A det diag_path
  · intro s
    refine ⟨false,fun t => transvection s.i s.j ((t:ℝ)*s.c),?_,?_,by simp [TransvectionStruct.toMatrix],?_⟩
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      simp [transvection,Matrix.single]; split_ifs <;> fun_prop
    · simp [transvection,reflect,diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [one_apply]
    · intro t; rw [det_transvection_of_ne _ _ s.hij]; norm_num
  · rintro A B _ _ ⟨m,F,cf,f0,f1,fd⟩ ⟨n,G,cg,g0,g1,gd⟩
    refine ⟨xor m n,fun t => F t*G t,cf.mul cg,?_,by change F 1*G 1=_; rw [f1,g1],fun t => ?_⟩
    · change F 0*G 0=_; rw [f0,g0]; simp only [reflect,diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal; funext i; fin_cases i <;> cases m <;> cases n <;> norm_num
    · change (F t*G t).det≠0; rw [det_mul]; exact mul_ne_zero (fd t) (gd t)

private noncomputable def coord := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

noncomputable def mirrorPoint (m : Bool) (p : Space) : Space := !₂[p 0,p 1,if m then -p 2 else p 2]

private theorem mirror_cont (m : Bool) : Continuous (mirrorPoint m) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi; intro i
  fin_cases i <;> cases m <;> simp <;> fun_prop

noncomputable def mirrorHomeomorph (m : Bool) : Space ≃ₜ Space where
  toFun := mirrorPoint m
  invFun := mirrorPoint m
  left_inv x := by ext i; fin_cases i <;> cases m <;> simp [mirrorPoint]
  right_inv x := by ext i; fin_cases i <;> cases m <;> simp [mirrorPoint]
  continuous_toFun := by exact mirror_cont m
  continuous_invFun := by exact mirror_cont m

theorem mirror_torus (m n : Bool) :
    mirrorPoint m '' torusTrefoil n=torusTrefoil (xor m n) := by
  rw [torusTrefoil,←Set.range_comp,torusTrefoil]
  apply congrArg range; funext t; ext i
  fin_cases i <;> cases m <;> cases n <;> simp [mirrorPoint]

theorem affine_image_type (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ m, AmbientIsotopic (E '' range (polygonMap v)) (mirrorPoint m '' range (polygonMap v)) := by
  let L := (coord.symm.toLinearEquiv.trans E.linear).trans coord.toLinearEquiv
  let A : M := LinearMap.toMatrix' L.toLinearMap
  have act (p : V) : A *ᵥ p=L p := congrArg (fun f : V →ₗ[ℝ] V => f p) (Matrix.toLin'_toMatrix' L.toLinearMap)
  have inj : Function.Injective A.mulVec := by intro x y eq; exact L.injective ((act x).symm.trans (eq.trans (act y)))
  have det := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  obtain ⟨m,F,cf,start,stop,fd⟩ := matrix_path A (isUnit_iff_ne_zero.mp det)
  let lin (t : Time) := coord.symm.toLinearMap.comp ((F t).mulVecLin.comp coord.toLinearMap)
  let move (t : Time) (x : Space) := lin t x+t.val • E 0
  have first (x : Space) : move 0 x=mirrorPoint m x := by
    change coord.symm (F 0 *ᵥ coord x)+(0:ℝ) • E 0=_
    rw [start,zero_smul,add_zero]
    ext i; fin_cases i <;> cases m <;> simp [reflect,mulVec_diagonal,coord,mirrorPoint]
  have last (x : Space) : move 1 x=E x := by
    change coord.symm (F 1 *ᵥ coord x)+(1:ℝ) • E 0=E x
    rw [stop,act,one_smul]
    change coord.symm (coord (E.linear (coord.symm (coord x))))+E 0=E x
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    simpa using (E.map_vadd' (0:Space) x).symm
  have linearEdge (t : Time) (p : Fin 6 × Ico (0:ℝ) 1) :
      polygonMap (move t ∘ v) p=move t (polygonMap v p) := by
    obtain ⟨i,s⟩ := p
    dsimp only [Function.comp_apply,polygonMap,move,edge]
    rw [map_add,map_smul,map_smul]; module
  have knots (t : Time) : Function.Injective (polygonMap (move t ∘ v)) := by
    intro x y eq
    have h : lin t (polygonMap v x)=lin t (polygonMap v y) := add_right_cancel ((linearEdge t x).symm.trans (eq.trans (linearEdge t y)))
    apply emb; apply coord.injective
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fd t))) (coord.symm.injective h)
  have con : Continuous (fun t : Time => move t ∘ v) := by
    apply continuous_pi; intro i
    change Continuous (fun t : Time => coord.symm (F t *ᵥ coord (v i))+t.val • E 0)
    apply Continuous.add _ (continuous_subtype_val.smul continuous_const)
    apply coord.symm.continuous.comp
    apply continuous_pi; intro j
    change Continuous (fun t : Time => ∑ k, F t j k * coord (v i) k)
    fun_prop
  have motion := embedded_hexagon_path _ con knots
  have image (t : Time) : range (polygonMap (move t ∘ v))=move t '' range (polygonMap v) := by
    rw [←Set.range_comp]; exact congrArg range (funext (linearEdge t))
  rw [image,image,funext first,funext last] at motion
  exact ⟨m,motion.symm⟩

end
end Tame.AffineHexagon
namespace Tame
open Set
noncomputable section

theorem AmbientIsotopic.conjugate {S T : Set Space} (h : AmbientIsotopic S T)
    (e : Space ≃ₜ Space) : AmbientIsotopic (e '' S) (e '' T) := by
  obtain ⟨H, cf, ci, start, stop⟩ := h
  let J (t : Time) := (e.symm.trans (H t)).trans e
  refine ⟨J, e.continuous.comp (cf.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))),
    e.continuous.comp (ci.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro x
    change e (H _ (e.symm x)) = x
    rw [start, e.apply_symm_apply]
  · rw [← stop, image_image, image_image]
    apply image_congr
    intro x _
    change e (H _ (e.symm (e x))) = e (H _ x)
    rw [e.symm_apply_apply]

theorem affine_formula (E : Space ≃ᵃ[ℝ] Space) (x : Space) :
    E x = E.linear x + E 0 := by
  simpa using E.map_vadd' (0 : Space) x

theorem polygonMap_affine (E : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    polygonMap (E ∘ v) = E ∘ polygonMap v := by
  funext q
  simp only [polygonMap, Function.comp_apply, edge]
  rw [affine_formula E (v q.1), affine_formula E (v (q.1+1)),
    affine_formula E ((1-(q.2 : ℝ)) • v q.1 + (q.2 : ℝ) • v (q.1+1))]
  simp only [map_add, map_smul]
  module

theorem affine_trefoil_polygon (E : Space ≃ᵃ[ℝ] Space) {v : Fin 6 → Space}
    (embedded : Function.Injective (polygonMap v)) {m : Bool}
    (type : AmbientIsotopic (range (polygonMap v)) (torusTrefoil m)) :
    ∃ n, AmbientIsotopic (range (polygonMap (E ∘ v))) (torusTrefoil n) := by
  obtain ⟨n, imageType⟩ := AffineHexagon.affine_image_type E v embedded
  have reflected := type.conjugate (AffineHexagon.mirrorHomeomorph n)
  change AmbientIsotopic (AffineHexagon.mirrorPoint n '' range (polygonMap v))
    (AffineHexagon.mirrorPoint n '' torusTrefoil m) at reflected
  rw [AffineHexagon.mirror_torus] at reflected
  refine ⟨xor n m, ?_⟩
  rw [polygonMap_affine, range_comp]
  exact imageType.trans reflected


theorem TrefoilHexagon.affine {v : Fin 6 → Space} (h : TrefoilHexagon v)
    (E : Space ≃ᵃ[ℝ] Space) : TrefoilHexagon (E ∘ v) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,affine_trefoil_polygon E emb iso⟩
  rw [polygonMap_affine]
  exact E.injective.comp emb
end
end Tame
