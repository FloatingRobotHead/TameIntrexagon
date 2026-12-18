module

public import CylinderBase
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section

/-!
# Lifting a homeomorphism of the open thickened torus

Lift the two angular coordinates separately, with prescribed values at a
single point. Lift the inverse from the corresponding image point. The
two composites lift the identity, so uniqueness gives a homeomorphism.
-/
namespace Tame.Cylinder
open Function Set
noncomputable section

theorem cover_cont : Continuous cover := by
  have c := AddCircle.continuous_mk' (1:ℝ)
  exact ((c.comp continuous_fst.fst).prodMk (c.comp continuous_fst.snd)).prodMk continuous_snd

theorem cover_surj : Surjective cover := by
  rintro ⟨⟨a,b⟩,t⟩
  obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico b
  exact ⟨((x,y),t),rfl⟩

theorem continuous_lift {f : Total → Base} (cf : Continuous f)
    (a b : Total) (e : cover b = f a) :
    ∃ g : Total → Total, Continuous g ∧ g a = b ∧ ∀ x, cover (g x) = f x := by
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨u,⟨hu,eu⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨_,cf.fst.fst⟩ a b.1.1 (congrArg (fun y => y.1.1) e)
  obtain ⟨v,⟨hv,ev⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨_,cf.fst.snd⟩ a b.1.2 (congrArg (fun y => y.1.2) e)
  refine ⟨fun x => ((u x,v x),(f x).2),
    (u.continuous.prodMk v.continuous).prodMk cf.snd,?_,?_⟩
  · exact Prod.ext (Prod.ext hu hv) (congrArg (fun y : Base => y.2) e.symm)
  intro x
  exact Prod.ext (Prod.ext (congrFun eu x) (congrFun ev x)) rfl

theorem lift_unique {f g : Total → Total} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ x, cover (f x) = cover (g x)) (a : Total) (agree : f a = g a) : f = g := by
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  have h := cov.eq_of_comp_eq cf.fst.fst cg.fst.fst
    (funext fun x => congrArg (fun y => y.1.1) (eq x)) a (congrArg (fun y => y.1.1) agree)
  have k := cov.eq_of_comp_eq cf.fst.snd cg.fst.snd
    (funext fun x => congrArg (fun y => y.1.2) (eq x)) a (congrArg (fun y => y.1.2) agree)
  funext x
  exact Prod.ext (Prod.ext (congrFun h x) (congrFun k x)) (congrArg (fun y : Base => y.2) (eq x))

theorem lift_at (H : Base ≃ₜ Base) (a b : Total) (e : cover b = H (cover a)) :
    ∃ G : Total ≃ₜ Total, G a = b ∧ ∀ x, cover (G x) = H (cover x) := by
  obtain ⟨g,cg,ga,lg⟩ := continuous_lift (H.continuous.comp cover_cont) a b e
  obtain ⟨h,ch,hb,lh⟩ := continuous_lift (H.symm.continuous.comp cover_cont) b a
    (by rw [Function.comp_apply,e,H.symm_apply_apply])
  have left : h ∘ g = id := by
    apply lift_unique (ch.comp cg) continuous_id _ a (by rw [Function.comp_apply,ga,hb]; rfl)
    intro x
    rw [Function.comp_apply,lh,Function.comp_apply,lg,Function.comp_apply,H.symm_apply_apply]
    rfl
  have right : g ∘ h = id := by
    apply lift_unique (cg.comp ch) continuous_id _ b (by rw [Function.comp_apply,hb,ga]; rfl)
    intro x
    rw [Function.comp_apply,lg,Function.comp_apply,lh,Function.comp_apply,H.apply_symm_apply]
    rfl
  exact ⟨⟨⟨g,h,congrFun left,congrFun right⟩,cg,ch⟩,ga,lg⟩

theorem lift (H : Base ≃ₜ Base) :
    ∃ G : Total ≃ₜ Total, ∀ x, cover (G x) = H (cover x) := by
  obtain ⟨b,e⟩ := cover_surj (H (cover 0))
  obtain ⟨G,_,eq⟩ := lift_at H 0 b e
  exact ⟨G,eq⟩

end
end Tame.Cylinder
