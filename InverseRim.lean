module
public import Statement

/-!
# Finite affine formulas for the inverse on the square rim

Fix a side of the square and one affine formula for the map into space.
If its restriction to the side has nonzero slope, one output coordinate
recovers the side parameter. If the slope vanishes, injectivity on the
rim makes the inverse constant on that piece.
-/
@[expose] public section
namespace WeakSakuma
open Set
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

theorem rim_inverse_form {d g : Plane → R3} {k : Plane → Plane}
    (form : Formulas slab d) (inj : InjOn d (range rim)) (gf : Formulas (range rim) g)
    (sub : MapsTo k (range rim) (range rim)) (eq : ∀ x ∈ range rim, d (k x) = g x) :
    FiniteAffine (range rim) (fun x => (k x).1) ∧
    FiniteAffine (range rim) (fun x => (k x).2) := by
  obtain ⟨ι,fin,c,A,form'⟩ := FiniteAffine.three (d := d) form.1 form.2.1 form.2.2
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  let U (i : ι × Bool × Bool) : Set Plane :=
    {x | x ∈ range rim ∧ g x = c i.1 + A i.1 ((k x).1,(k x).2,0) ∧
      (if i.2.1 then (k x).1 else (k x).2) = sign i.2.2}
  have cover (x : Plane) (hx : x ∈ range rim) : ∃ i, x ∈ U i := by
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
    have incl : U i ⊆ range rim := fun _ h => h.1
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

end
end WeakSakuma
end
