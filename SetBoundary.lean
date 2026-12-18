module
public import LooseDisk
public import RimSlope
public import ConeAffine
public import ConeRim
public import InverseRim

/-!
# Restoring the prescribed boundary

The projection of the required boundary is injective and has a finite
family of affine formulas. These two facts suffice to recover the change
of parameter from an arbitrary PL square with the same boundary set.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : T → X} {U : Set X} {q : X → R3}

theorem LooseDisk.prescribe (D : LooseDisk q (range a) U) (ha : IsEmbedding a)
    (inj : Injective (q ∘ a)) {g : Plane → R3}
    (gf : Formulas (range rim) g) (edge : ∀ s, g (rim s) = q (a s)) :
    ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧ Formulas slab (q ∘ d) ∧
      (∀ s, d (rim s) = a s) ∧ (∀ x, ‖x‖ < 1 → d x ∈ U) := by
  obtain ⟨d,cd,id',form,same,inside⟩ := D
  obtain ⟨k,ck,ik,mk,h⟩ := match_square_rim cd id' ha same
  have iq : InjOn q (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    exact congrArg a (inj e)
  have iq' : InjOn (q ∘ d) (range rim) := by
    have maps : MapsTo d (range rim) (range a) := by
      rintro _ ⟨s,rfl⟩
      rw [← same]
      exact mem_range_self (f := d ∘ rim) s
    exact iq.comp (id'.mono rim_subset_slab) maps
  obtain ⟨l,r⟩ := rim_inverse_form form iq' gf mk (by
    rintro _ ⟨s,rfl⟩
    rw [comp_apply,h,edge])
  obtain ⟨K,cK,iK,nK,bK,rK⟩ := extend_rim_map ck ik mk
  have zK : K 0 = 0 := norm_eq_zero.mp ((nK 0).trans norm_zero)
  have sK : MapsTo K slab slab := fun x hx => (nK x).trans_le hx
  refine ⟨d ∘ K,cd.comp cK.continuousOn sK,id'.comp iK.injOn sK,?_,?_,?_⟩
  · exact form_comp form sK
      (cone_affine (F := fun x => (K x).1) l (congrArg Prod.fst zK)
        (fun x hx => congrArg Prod.fst (rK x hx)))
      (cone_affine (F := fun x => (K x).2) r (congrArg Prod.snd zK)
        (fun x hx => congrArg Prod.snd (rK x hx)))
  · intro s
    rw [comp_apply,bK (mem_range_self s),h]
  · exact fun x hx => inside _ ((nK x).trans_lt hx)

theorem LooseDisk.slope_replace {F : Domain → R3} {m : ℤ}
    (D : LooseDisk q (range a) U) (ha : IsEmbedding a)
    (pl : ChartFormulas F) (em : IsClosedEmbedding (slope F m))
    (e : q ∘ a = slope F m) : PLReplace q a U := by
  obtain ⟨g,gf,edge⟩ := rim_slope pl m
  exact fun _ => D.prescribe ha (e.symm ▸ em.injective) gf
    (fun s => (edge s).trans (congrFun e.symm s))

end
end WeakSakuma
end
