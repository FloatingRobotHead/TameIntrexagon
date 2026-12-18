module
public import PLFace

/-!
# Inversion over an arbitrary part of the square rim and coning

Fix a side of the square and one affine formula for the map into space.
If its restriction to the side has nonzero slope, one output coordinate
recovers the side parameter. If the slope vanishes, injectivity on the
rim makes the inverse constant on that piece.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Metric
noncomputable section

private theorem finite_affine_patch {S : Set Plane} {f : Plane → ℝ}
    {ι : Type} [Finite ι] (U : ι → Set Plane)
    (cover : ∀ x ∈ S, ∃ i, x ∈ U i) (ff : ∀ i, FiniteAffine (U i) f) :
    FiniteAffine S f := by
  unfold FiniteAffine at ff
  choose J hJ c a b h using ff
  letI : ∀ i, Finite (J i) := hJ
  refine ⟨(Σ i, J i),inferInstance,fun p => c p.1 p.2,fun p => a p.1 p.2,
    fun p => b p.1 p.2,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨j,hj⟩ := h i x hi
  exact ⟨⟨i,j⟩,hj⟩

private theorem recover_scalar {S : Set Plane} {p f : Plane → ℝ} {a b : ℝ}
    (ff : FiniteAffine S f) (hb : b ≠ 0) (eq : ∀ x ∈ S, f x = a + p x * b) :
    FiniteAffine S p := by
  refine ((ff.sub (FiniteAffine.const S a)).smul b⁻¹).congr ?_
  intro x hx
  dsimp only
  rw [eq x hx]
  field_simp
  ring

private theorem recover_parameter {S : Set Plane} {p : Plane → ℝ} {g : Plane → R3}
    {a b : R3} (gf : Formulas S g) (eq : ∀ x ∈ S, g x = a + p x • b)
    (uniq : ∀ x ∈ S, ∀ y ∈ S, g x = g y → p x = p y) : FiniteAffine S p := by
  by_cases h₁ : b.1 = 0
  · by_cases h₂ : b.2.1 = 0
    · by_cases h₃ : b.2.2 = 0
      · have hb : b = 0 := Prod.ext h₁ (Prod.ext h₂ h₃)
        by_cases ne : S.Nonempty
        · obtain ⟨y,hy⟩ := ne
          refine (FiniteAffine.const S (p y)).congr ?_
          intro x hx
          apply uniq y hy x hx
          rw [eq x hx,eq y hy,hb,smul_zero,smul_zero]
        exact (FiniteAffine.const S 0).congr (fun x hx => (ne ⟨x,hx⟩).elim)
      exact recover_scalar (a := a.2.2) gf.2.2 h₃
        (fun x hx => congrArg (fun y : R3 => y.2.2) (eq x hx))
    exact recover_scalar (a := a.2.1) gf.2.1 h₂
      (fun x hx => congrArg (fun y : R3 => y.2.1) (eq x hx))
  exact recover_scalar (a := a.1) gf.1 h₁ (fun x hx => congrArg Prod.fst (eq x hx))

private theorem recover_side {S : Set Plane} {k : Plane → Plane} {g : Plane → R3}
    {c : R3} {A : R3 →ₗ[ℝ] R3} {t : ℝ}
    (gf : Formulas S g) (eq : ∀ x ∈ S, g x = c + A ((k x).1,(k x).2,0))
    (uniq : ∀ x ∈ S, ∀ y ∈ S, g x = g y → k x = k y)
    (side : (∀ x ∈ S, (k x).1 = t) ∨ (∀ x ∈ S, (k x).2 = t)) :
    FiniteAffine S (fun x => (k x).1) ∧ FiniteAffine S (fun x => (k x).2) := by
  rcases side with h|h
  · refine ⟨(FiniteAffine.const S t).congr (fun x hx => (h x hx).symm),
      recover_parameter (a := c + A (t,0,0)) (b := A (0,1,0)) gf ?_
        (fun x hx y hy e => congrArg Prod.snd (uniq x hx y hy e))⟩
    intro x hx
    have decomp : ((k x).1,(k x).2,(0 : ℝ)) = (t,0,0) + (k x).2 • (0,1,0) := by
      ext <;> simp [h x hx]
    rw [eq x hx,decomp,map_add,map_smul,add_assoc]
  refine ⟨recover_parameter (a := c + A (0,t,0)) (b := A (1,0,0)) gf ?_
      (fun x hx y hy e => congrArg Prod.fst (uniq x hx y hy e)),
    (FiniteAffine.const S t).congr (fun x hx => (h x hx).symm)⟩
  intro x hx
  have decomp : ((k x).1,(k x).2,(0 : ℝ)) = (0,t,0) + (k x).1 • (1,0,0) := by
    ext <;> simp [h x hx]
  rw [eq x hx,decomp,map_add,map_smul,add_assoc]

theorem rim_inverse_form_on {S : Set Plane} {d g : Plane → R3} {k : Plane → Plane}
    (form : Formulas slab d) (inj : InjOn d (range rim)) (gf : Formulas S g)
    (sub : MapsTo k S (range rim)) (eq : ∀ x ∈ S, d (k x) = g x) :
    FiniteAffine S (fun x => (k x).1) ∧
    FiniteAffine S (fun x => (k x).2) := by
  obtain ⟨ι,fin,c,A,form'⟩ := FiniteAffine.three (d := d) form.1 form.2.1 form.2.2
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  let U (i : ι × Bool × Bool) : Set Plane :=
    {x | x ∈ S ∧ g x = c i.1 + A i.1 ((k x).1,(k x).2,0) ∧
      (if i.2.1 then (k x).1 else (k x).2) = sign i.2.2}
  have cover (x : Plane) (hx : x ∈ S) : ∃ i, x ∈ U i := by
    have norm : ‖k x‖ = 1 := by
      obtain ⟨s,hs⟩ := sub hx
      rw [← hs,rim_norm]
    obtain ⟨i,hi⟩ := form' ((k x).1,(k x).2,0) norm.le
    have out : g x = c i + A i ((k x).1,(k x).2,0) := (eq x hx).symm.trans hi
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_eq_max_neg,abs_eq_max_neg] at norm
    have cases : (k x).1 = 1 ∨ (k x).1 = -1 ∨ (k x).2 = 1 ∨ (k x).2 = -1 := by grind
    rcases cases with h|h|h|h
    · exact ⟨(i,true,true),hx,out,h⟩
    · exact ⟨(i,true,false),hx,out,h⟩
    · exact ⟨(i,false,true),hx,out,h⟩
    exact ⟨(i,false,false),hx,out,h⟩
  have ff (i : ι × Bool × Bool) :
      FiniteAffine (U i) (fun x => (k x).1) ∧ FiniteAffine (U i) (fun x => (k x).2) := by
    have incl : U i ⊆ S := fun _ h => h.1
    have fg : Formulas (U i) g :=
      ⟨gf.1.mono incl,gf.2.1.mono incl,gf.2.2.mono incl⟩
    refine recover_side (c := c i.1) (A := A i.1) (t := sign i.2.2) fg
      (fun x hx => hx.2.1) ?_ ?_
    · intro x hx y hy e
      exact inj (sub hx.1) (sub hy.1) ((eq x hx.1).trans (e.trans (eq y hy.1).symm))
    cases h : i.2.1
    · exact Or.inr (fun x hx => by simpa [h] using hx.2.2)
    exact Or.inl (fun x hx => by simpa [h] using hx.2.2)
  exact ⟨finite_affine_patch U cover (fun i => (ff i).1),
    finite_affine_patch U cover (fun i => (ff i).2)⟩

namespace Terminal.HalfSquare

theorem pl_cone (e : Rim ≃ₜ Rim) {k : Plane → Plane}
    (eq : ∀ x : Rim, k x.val = (e x).val)
    (hx : FiniteAffine (range rim) (fun x => (k x).1))
    (hy : FiniteAffine (range rim) (fun x => (k x).2)) :
    ∃ E : Box ≃ₜ Box, (∀ x : Rim, E (edge x) = edge (e x)) ∧
      ∃ K : Plane → Plane, (∀ x : Box, K x.val = (E x).val) ∧
        FiniteAffine slab (fun x => (K x).1) ∧ FiniteAffine slab (fun x => (K x).2) := by
  have im (x : Rim) : x.val ∈ range rim := by
    obtain ⟨s,rfl⟩ := square.surjective x
    exact mem_range_self (f := rim) s
  have cont : ContinuousOn k (range rim) := by
    rw [show range rim = sphere (0 : Plane) 1 from
      Set.Subset.antisymm (by rintro _ ⟨s,rfl⟩; exact (square s).property)
        (fun x hx => im ⟨x,hx⟩)]
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact e.continuous.subtype_val.congr (fun x => (eq x).symm)
  have inj : InjOn k (range rim) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
    have d := (eq (square s)).symm.trans (h.trans (eq (square t)))
    exact congrArg Subtype.val (e.injective (Subtype.ext d))
  have into : MapsTo k (range rim) (range rim) := by
    rintro _ ⟨s,rfl⟩
    exact (eq (square s)).symm ▸ im (e (square s))
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map cont inj into
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have onto : Surjective K := by
    intro y
    by_cases h : y = 0
    · exact ⟨0,zK.trans h.symm⟩
    have hy := norm_pos_iff.mpr h
    let t : Rim := square (angle y hy)
    let x := e.symm t
    have n : ‖‖y‖ • x.val‖ = ‖y‖ := by
      have u : ‖x.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.property
      rw [norm_smul_of_nonneg hy.le,u,mul_one]
    refine ⟨‖y‖ • x.val,?_⟩
    rw [rK _ (n.symm ▸ hy),n,inv_smul_smul₀ hy.ne',eq,show e x = t from e.apply_symm_apply t]
    change ‖y‖ • rim (angle y hy) = y
    rw [rim_angle,smul_inv_smul₀ hy.ne']
  let f : Box → Box := fun x => ⟨K x.val,by
    simpa only [mem_closedBall,dist_zero_right,nK] using x.property⟩
  have cf : Continuous f := (cK.comp continuous_subtype_val).subtype_mk _
  have bf : Bijective f := by
    refine ⟨fun x y h => Subtype.ext (iK (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    have b : x ∈ closedBall (0 : Plane) 1 := by
      have h : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
      rw [mem_closedBall,dist_zero_right,← nK,hx]
      exact h
    exact ⟨⟨x,b⟩,Subtype.ext hx⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) cf
  exact ⟨E,fun x => Subtype.ext ((bK (im x)).trans (eq x)),K,fun _ => rfl,
    cone_affine (F := fun x => (K x).1) hx (congrArg Prod.fst zK)
      (fun x h => congrArg Prod.fst (rK x h)),
    cone_affine (F := fun x => (K x).2) hy (congrArg Prod.snd zK)
      (fun x h => congrArg Prod.snd (rK x h))⟩

end Terminal.HalfSquare
end
end WeakSakuma
end
