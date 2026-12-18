module

public import Tame.Continuation

@[expose] public section

namespace Tame.Continuation
open Set

/-- If some continuum in a compact space can meet each finite collection
of closed targets, a single component meets all the targets. -/
theorem one_component {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (ha : IsCompact A) (F : ℕ → Set X) (hf : ∀ n, IsClosed (F n))
    (finite : ∀ s : Finset ℕ, ∃ C ⊆ A, IsConnected C ∧ (C ∩ F 0).Nonempty ∧
      ∀ n ∈ s, (C ∩ F n).Nonempty) :
    ∃ B ⊆ A, IsCompact B ∧ IsConnected B ∧ ∀ n, (B ∩ F n).Nonempty := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ha
  let S (n : ℕ) := {x : A | (connectedComponentIn A x.val ∩ F n).Nonempty}
  -- If a component misses a closed target, so do all components in
  -- some clopen neighborhood of it.
  have closed (n : ℕ) : IsClosed (S n) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have misses : connectedComponent x ⊆ (Subtype.val ⁻¹' F n)ᶜ := by
      intro z hz hzn
      apply hx
      refine ⟨z.val,?_,hzn⟩
      rw [connectedComponentIn_eq_image x.property]
      exact mem_image_of_mem _ hz
    obtain ⟨V,hV,hxV,sub⟩ := clopen_between x
      ((hf n).preimage continuous_subtype_val).isOpen_compl misses
    refine ⟨V,?_,hV.isOpen,hxV⟩
    rintro y hy ⟨z,hz,hzn⟩
    rw [connectedComponentIn_eq_image y.property] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact sub (hV.connectedComponent_subset hy hw) hzn
  have meet (s : Finset ℕ) : (⋂ n ∈ s, S n).Nonempty := by
    obtain ⟨C,sub,conn,⟨x,hx,_⟩,visit⟩ := finite s
    refine ⟨⟨x,sub hx⟩,mem_iInter₂.mpr ?_⟩
    intro n hn
    obtain ⟨y,hy,hyn⟩ := visit n hn
    exact ⟨y,conn.2.subset_connectedComponentIn hx sub hy,hyn⟩
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closed meet
  refine ⟨connectedComponentIn A x.val,connectedComponentIn_subset _ _,?_,
    isConnected_connectedComponentIn_iff.mpr x.property,mem_iInter.mp hx⟩
  rw [connectedComponentIn_eq_image x.property]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

end Tame.Continuation
