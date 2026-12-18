module

public import Tame.Continuation
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace Tame.Continuation
open Set

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [CompactSpace Y]

/-- Force all tests on one component of the base by allowing a locally
constant choice of test. Witnesses in the total space may vary with the test. -/
theorem universal_component [Nonempty X] (π : Y → X) (cp : Continuous π)
    (hit : ι → Set Y) (closed : ∀ i, IsClosed (hit i))
    (force : ∀ f : X → ι, IsLocallyConstant f → ∃ y, y ∈ hit (f (π y))) :
    ∃ x : X, ∀ i, ∃ y, π y ∈ connectedComponent x ∧ y ∈ hit i := by
  by_cases ne : Nonempty ι
  · letI := ne
    let T (i : ι) := π '' hit i
    have hc (i : ι) : IsClosed (T i) := ((closed i).isCompact.image cp).isClosed
    have hu : Unavoidable T := by
      intro tag _ cl
      obtain ⟨y, hy⟩ := force tag (IsLocallyConstant.iff_isOpen_fiber.mpr
        (fun i => (cl i).isOpen))
      exact ⟨π y, mem_image_of_mem _ hy⟩
    obtain ⟨x, hx⟩ := (unavoidable_iff T hc).mp hu
    refine ⟨x, ?_⟩
    intro i
    obtain ⟨_, hy, y, hi, rfl⟩ := hx i
    exact ⟨y, hy, hi⟩
  · exact ⟨Classical.arbitrary X, fun i => (ne ⟨i⟩).elim⟩

/-- The union of the components meeting all projected targets is closed. -/
theorem universal_components_closed (π : Y → X) (cp : Continuous π)
    (hit : ι → Set Y) (closed : ∀ i, IsClosed (hit i)) :
    IsClosed {x : X | ∀ i, ∃ y, π y ∈ connectedComponent x ∧ y ∈ hit i} := by
  rw [setOf_forall]
  apply isClosed_iInter
  intro i
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have misses : connectedComponent x ⊆ (π '' hit i)ᶜ := by
    rintro _ hh ⟨y, hy, rfl⟩
    exact hx ⟨y, hh, hy⟩
  obtain ⟨V, hV, hxV, sub⟩ := clopen_between x
    ((closed i).isCompact.image cp).isClosed.isOpen_compl misses
  refine ⟨V, ?_, hV.isOpen, hxV⟩
  rintro x' hx' ⟨y, hy, hi⟩
  exact sub (hV.connectedComponent_subset hx' hy) (mem_image_of_mem _ hi)

end Tame.Continuation
