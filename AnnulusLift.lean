module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Circle-valued maps on an open cylinder

Lift a map to the universal cover. The increment under one turn is a
constant integer. Two such integers admit a nontrivial integral relation,
so a corresponding combination of the lifts descends to a real function.
-/
namespace Tame
open Set Topology
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)

namespace AnnulusLift
variable {X : Type*} [TopologicalSpace X]

def project : C(ℝ × X, 𝕋 × X) :=
  ⟨fun p => (p.1,p.2),((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
    continuous_snd⟩

theorem quotient : IsQuotientMap (project (X := X)) := by
  have op : IsOpenMap (project (X := X)) :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap.prodMap IsOpenMap.id
  refine op.isQuotientMap project.continuous ?_
  rintro ⟨u,x⟩
  obtain ⟨v,_,rfl⟩ := AddCircle.eq_coe_Ico u
  exact ⟨(v,x),rfl⟩

theorem descend (H : C(ℝ × X,ℝ)) (per : ∀ x, Function.Periodic (fun t => H (t,x)) 1) :
    ∃ h : C(𝕋 × X,ℝ), ∀ p, h (project p) = H p := by
  have factor : Function.FactorsThrough H project := by
    rintro ⟨u,x⟩ ⟨v,y⟩ he
    change ((u : 𝕋),x) = ((v : 𝕋),y) at he
    obtain ⟨eq,rfl⟩ := Prod.mk.inj he
    have h0 : ((u-v : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub,eq,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h0
    have h := (per x).zsmul n v
    rw [hn,add_sub_cancel] at h
    exact h
  exact ⟨quotient.lift H factor,ContinuousMap.congr_fun (quotient.lift_comp H factor)⟩

variable [SimplyConnectedSpace (ℝ × X)] [LocallyPathConnectedSpace (ℝ × X)]

theorem lift_increment (f : C(𝕋 × X, 𝕋)) :
    ∃ F : C(ℝ × X,ℝ), (∀ p, (F p : 𝕋) = f (project p)) ∧
      ∃ n : ℤ, ∀ t x, F (t+1,x) = F (t,x) + n := by
  let a : ℝ × X := Classical.arbitrary _
  obtain ⟨u,_,hu⟩ := AddCircle.eq_coe_Ico (f (project a))
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨F,⟨_,eq⟩,_⟩ := cov.existsUnique_continuousMap_lifts (f.comp project) a u hu
  have lift (p) : (F p : 𝕋) = f (project p) := congrFun eq p
  let d (p : ℝ × X) := F (p.1+1,p.2) - F p
  have cd : Continuous d := (F.continuous.comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub F.continuous
  have dz (p) : (d p : 𝕋) = 0 := by
    have same : project (p.1+1,p.2) = project p := by
      refine Prod.ext ?_ rfl
      change ((p.1+1 : ℝ) : 𝕋) = (p.1 : 𝕋)
      exact (AddCircle.coe_add (1:ℝ) p.1 1).trans
        ((congrArg ((p.1 : 𝕋) + ·) (AddCircle.coe_period (1:ℝ))).trans (add_zero _))
    unfold d
    rw [AddCircle.coe_sub,lift,lift,same,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp (dz a)
  rw [zsmul_one] at hn
  refine ⟨F,lift,n,?_⟩
  intro t x
  have h := cov.const_of_comp cd (fun p q => (dz p).trans (dz q).symm) (t,x) a
  exact sub_eq_iff_eq_add'.mp (h.trans hn.symm)

theorem dependent (f g : C(𝕋 × X, 𝕋)) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ∃ h : C(𝕋 × X,ℝ), ∀ x,
      (h x : 𝕋) = m • f x + n • g x := by
  obtain ⟨F,lF,a,dF⟩ := lift_increment f
  obtain ⟨G,lG,b,dG⟩ := lift_increment g
  have rel : ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m*a+n*b = 0 := by
    by_cases ha : a = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
    · exact ⟨-b,a,Or.inr ha,by ring⟩
  obtain ⟨m,n,hne,he⟩ := rel
  let H : C(ℝ × X,ℝ) := ⟨fun p => m • F p + n • G p,
    (F.continuous.zsmul m).add (G.continuous.zsmul n)⟩
  have per (x) : Function.Periodic (fun t => H (t,x)) 1 := by
    intro t
    change m • F (t+1,x) + n • G (t+1,x) = m • F (t,x) + n • G (t,x)
    rw [dF,dG,smul_add,smul_add,add_add_add_comm,zsmul_eq_mul (a:ℝ),zsmul_eq_mul (b:ℝ)]
    rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_add,he,Int.cast_zero,add_zero]
  obtain ⟨h,lh⟩ := descend H per
  refine ⟨m,n,hne,h,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := quotient.surjective x
  rw [lh]
  change ((m • F p + n • G p : ℝ) : 𝕋) = _
  rw [AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_zsmul,lF,lG]

end AnnulusLift

theorem cylinder_dependent {r R : ℝ} (lt : r < R) (f g : C(𝕋 × Ioo r R, 𝕋)) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ∃ h : C(𝕋 × Ioo r R,ℝ), ∀ x,
      (h x : 𝕋) = m • f x + n • g x := by
  letI : ContractibleSpace (Ioo r R) :=
    (convex_Ioo (𝕜 := ℝ) r R).contractibleSpace (nonempty_Ioo.mpr lt)
  letI : LocallyPathConnectedSpace (ℝ × Ioo r R) :=
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).locallyPathConnectedSpace
  exact AnnulusLift.dependent f g

end
end Tame
