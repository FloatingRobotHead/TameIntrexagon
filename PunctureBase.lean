module
public import SakumaIII

/-!
# Sections of coverings

The property used on punctured charts only asks for a continuous
section of each surjective covering. It is invariant under homeomorphisms.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

def LocalTrivial (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (p : Y → X), IsCoveringMap p → Surjective p →
    ∃ s : X → Y, Continuous s ∧ ∀ x, p (s x) = x

namespace LocalTrivial
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

theorem homeomorph (h : LocalTrivial X) (e : X ≃ₜ Z) : LocalTrivial Z := by
  intro Y _ p cov onto
  obtain ⟨s,cs,sec⟩ := h _ (cov.homeomorph_comp e.symm) (e.symm.surjective.comp onto)
  refine ⟨s ∘ e.symm,cs.comp e.symm.continuous,fun z => e.symm.injective ?_⟩
  exact sec _

theorem contractible [ContractibleSpace X] : LocalTrivial X := by
  intro Y _ p cov onto
  obtain ⟨x,h⟩ := id_nullhomotopic X
  obtain ⟨H⟩ := h.symm
  obtain ⟨y,hy⟩ := onto x
  let t := ContinuousMap.const X y
  have zero : ∀ z, H (0,z) = p (t z) := fun z => (H.map_zero_left z).trans hy.symm
  let G := cov.liftHomotopy H.toContinuousMap t zero
  refine ⟨fun z => G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  exact fun z => (congrFun (cov.liftHomotopy_lifts H.toContinuousMap t zero)
    (1,z)).trans (H.map_one_left z)

end LocalTrivial
end
end WeakSakuma
end
