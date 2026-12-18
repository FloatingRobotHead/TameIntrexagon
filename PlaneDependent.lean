module

public import AnnulusDependent
public import PlanePush
public import PlaneFactor

@[expose] public section

/-! On a compact set with exactly two complementary domains, every two
circle coordinates satisfy an integral relation modulo real lifts.
Move both finite sets of zeros together, fixing the compactum pointwise.
This puts both angle maps on a single annulus. -/
namespace Tame
open Set WeakSakuma PhaseEdges
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1 : ℝ)

theorem plane_dependent {K : Set P} (cp : IsCompact K) {a b : P} (ha : a ∉ K) (hb : b ∉ K)
    (sep : ¬JoinedIn Kᶜ a b) (conn : ∀ z ∉ K, JoinedIn Kᶜ a z ∨ JoinedIn Kᶜ b z)
    (f g : C(↥K,𝕋)) : ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      ∃ h : C(↥K,ℝ), ∀ x, (h x : 𝕋) = m • f x + n • g x := by
  obtain ⟨F,cF,zF,nF,u,eu⟩ := plane_factor cp f
  obtain ⟨G,cG,zG,nG,v,ev⟩ := plane_factor cp g
  have dis : Disjoint ({x | F x = 0} ∪ {x | G x = 0}) K := by
    apply disjoint_left.mpr
    rintro x (e|e) hx
    · exact nF ⟨x,hx⟩ e
    · exact nG ⟨x,hx⟩ e
  obtain ⟨A,c,r,R,fix,hr,lt,i,z⟩ := plane_push_two cp ha hb sep conn (zF.union zG) dis
  let U := {x : P | r < dist x c ∧ dist x c < R}
  let j (x : K) : U := ⟨x.val,i x x.property⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have avoid (x : U) : A.symm x.val ∉ {y | F y = 0} ∪ {y | G y = 0} := by
    intro hx
    have h := z _ hx
    rw [A.apply_symm_apply] at h
    exact h.elim (not_lt_of_gt x.property.1) (not_lt_of_gt x.property.2)
  have ca := A.symm.continuous.comp (continuous_subtype_val (p := fun x => x ∈ U))
  let S : C(↥U,𝕋) := ⟨fun x => arg (F (A.symm x.val)),
    arg_cont (cF.comp ca) (fun x h => avoid x (Or.inl h))⟩
  let T : C(↥U,𝕋) := ⟨fun x => arg (G (A.symm x.val)),
    arg_cont (cG.comp ca) (fun x h => avoid x (Or.inr h))⟩
  obtain ⟨m,n,hne,h,eh⟩ := annulus_dependent c hr lt S T
  refine ⟨m,n,hne,⟨fun x => m • u x + n • v x + h (j x),?_⟩,?_⟩
  · exact ((u.continuous.const_smul m).add
      (v.continuous.const_smul n)).add (h.continuous.comp cj)
  intro x
  have back : A.symm (j x).val = x.val := A.symm_apply_eq.mpr (fix x.property).symm
  have e := eh (j x)
  change (h (j x) : 𝕋) = m • arg (F (A.symm (j x).val)) + n • arg (G (A.symm (j x).val)) at e
  rw [back] at e
  change ((m • u x + n • v x + h (j x) : ℝ) : 𝕋) = _
  rw [AddCircle.coe_add,AddCircle.coe_add,e,eu,ev,smul_add,smul_add,
    AddCircle.coe_zsmul,AddCircle.coe_zsmul]
  abel

end
end Tame
