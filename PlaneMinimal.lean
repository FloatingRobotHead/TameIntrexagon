module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-! Compact path separators contain minimal closed path separators. -/
namespace Tame
open Set

/-- A path missing the intersection of a chain of closed sets misses
some member of the chain, by compactness of its image. -/
theorem plane_minimal {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hc : IsCompact K) {a b : E} (sep : ¬JoinedIn Kᶜ a b) :
    ∃ C ⊆ K, IsCompact C ∧ ¬JoinedIn Cᶜ a b ∧ ∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b := by
  let S : Set (Set E) := {C | IsClosed C ∧ ¬JoinedIn Cᶜ a b}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ D ∈ S, ∀ s ∈ c, D ⊆ s := by
    intro c sub ch ne
    letI : Nonempty c := ne.to_subtype
    refine ⟨⋂ i : c, i.val, ⟨isClosed_iInter (fun i => (sub i.property).1),?_⟩,
      fun s hs => iInter_subset (fun i : c => i.val) ⟨s,hs⟩⟩
    rintro ⟨p,hp⟩
    have cov : range p ⊆ ⋃ i : c, i.valᶜ := by
      rw [←compl_iInter]
      exact range_subset_iff.mpr hp
    have dir : Directed (· ⊆ ·) (fun i : c => i.valᶜ) := by
      intro i j
      rcases ch.total i.property j.property with h|h
      · exact ⟨i,Subset.rfl,compl_subset_compl.mpr h⟩
      · exact ⟨j,compl_subset_compl.mpr h,Subset.rfl⟩
    obtain ⟨i,hi⟩ := (isCompact_range p.continuous).elim_directed_cover
      (fun i : c => i.valᶜ) (fun i => (sub i.property).1.isOpen_compl) cov dir
    exact (sub i.property).2 ⟨p,range_subset_iff.mp hi⟩
  obtain ⟨C,hC,⟨cl,nj⟩,m⟩ := zorn_superset_nonempty S chain K ⟨hc.isClosed,sep⟩
  refine ⟨C,hC,hc.of_isClosed_subset cl hC,nj,?_⟩
  intro D d hd
  by_contra bad
  exact d.2 (m ⟨hd,bad⟩ d.1)

end Tame
