module

public import SeparatorLift

@[expose] public section

/-!
# Frontiers and proper subsets of minimal separators

The component of each marked point has the whole minimal separator as
its frontier. When there are just two complementary components, removing
a proper closed subset of the separator leaves a path connected space.
-/
namespace Tame
open Set
variable {X : Type*} [TopologicalSpace X] {a b : X}

theorem path_hits_frontier {U : Set X} (ha : a ∈ U) (hb : b ∉ U) :
    ¬JoinedIn (frontier U)ᶜ a b := by
  rintro ⟨p,hp⟩
  have start : (0 : unitInterval) ∈ p ⁻¹' U := by simpa using ha
  have stop : (1 : unitInterval) ∉ p ⁻¹' U := by simpa using hb
  obtain ⟨t,ht⟩ := nonempty_frontier_iff.mpr
    (show (p ⁻¹' U).Nonempty ∧ p ⁻¹' U ≠ univ from
      ⟨⟨0,start⟩,fun e => stop (e.symm ▸ mem_univ _)⟩)
  exact hp t (p.continuous.frontier_preimage_subset U ht)

variable [LocallyPathConnectedSpace X] {K : Set X}

theorem minimal_frontier (cl : IsClosed K) (ha : a ∉ K) (sep : ¬JoinedIn Kᶜ a b)
    (min : ∀ D ⊂ K, IsClosed D → JoinedIn Dᶜ a b) :
    frontier (pathComponentIn Kᶜ a) = K := by
  have sub : frontier (pathComponentIn Kᶜ a) ⊆ K := by
    simpa only [compl_compl] using frontier_reached cl.isOpen_compl a
  apply Subset.antisymm sub
  by_contra strict
  exact path_hits_frontier (mem_pathComponentIn_self ha) sep (min _ ⟨sub,strict⟩ isClosed_frontier)

theorem proper_nonseparating (cl : IsClosed K) (ha : a ∉ K) (sep : ¬JoinedIn Kᶜ a b)
    (min : ∀ D ⊂ K, IsClosed D → JoinedIn Dᶜ a b)
    (conn : ∀ z ∉ K, JoinedIn Kᶜ a z ∨ JoinedIn Kᶜ b z)
    {D : Set X} (lt : D ⊂ K) (cd : IsClosed D) : IsPathConnected Dᶜ := by
  have sub : Kᶜ ⊆ Dᶜ := compl_subset_compl.mpr lt.1
  refine ⟨a,sub ha,?_⟩
  intro z hz
  by_cases h : z ∈ K
  · rw [←minimal_frontier cl ha sep min] at h
    obtain ⟨y,hy,ya⟩ := mem_closure_iff.mp h.1 _
      (cd.isOpen_compl.pathComponentIn z) (mem_pathComponentIn_self hz)
    exact ((show JoinedIn Kᶜ a y from ya).mono sub).trans (JoinedIn.symm hy)
  rcases conn z h with p|p
  · exact p.mono sub
  exact (min _ lt cd).trans (p.mono sub)

end Tame
