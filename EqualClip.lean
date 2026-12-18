module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! A cutoff supported inside a given open neighborhood. -/
namespace Tame.Ray.Box
open Set

theorem clip {X : Type*} [TopologicalSpace X] [NormalSpace X] {L O : Set X}
    (cl : IsClosed L) (op : IsOpen O) (sub : L ⊆ O) :
    ∃ V₀ : Set X, IsOpen V₀ ∧ L ⊆ V₀ ∧
      ∃ Z₀ : Set X, IsClosed Z₀ ∧ Z₀ ⊆ O ∧ V₀ ⊆ interior Z₀ ∧
        ∃ β : C(X,ℝ), (∀ x, β x ∈ Icc (0:ℝ) 1) ∧
          (∀ x, x ∉ Z₀ → β x = 0) ∧ ∀ x ∈ V₀, β x = 1 := by
  obtain ⟨U,ou,lu,inside⟩ := normal_exists_closure_subset cl op sub
  obtain ⟨V,ov,lv,inc⟩ := normal_exists_closure_subset cl ou lu
  obtain ⟨β,zero,one,bd⟩ := exists_continuous_zero_one_of_isClosed
    ou.isClosed_compl (isClosed_closure (s := V))
    (disjoint_left.mpr fun _ h k => h (inc k))
  exact ⟨V,ov,lv,closure U,isClosed_closure,inside,
    (subset_closure.trans inc).trans (interior_maximal subset_closure ou),β,bd,
    fun _ h => zero (fun q => h (subset_closure q)),fun _ h => one (subset_closure h)⟩

end Tame.Ray.Box
