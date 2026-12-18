module

public import OneComponent

@[expose] public section

namespace Tame.Continuation
open Set

/-- A finite collection of compact spaces may share the finite tests.
One space then contains a single component meeting every target. -/
theorem finite_components {X I : Type*} [TopologicalSpace X] [T2Space X]
    {D : Set I} (fin : D.Finite) (A : I → Set X) (ca : ∀ i ∈ D, IsCompact (A i))
    (F : ℕ → Set X) (hf : ∀ n, IsClosed (F n))
    (finite : ∀ s : Finset ℕ, ∃ i ∈ D, ∃ C ⊆ A i, IsConnected C ∧
      (C ∩ F 0).Nonempty ∧ ∀ n ∈ s, (C ∩ F n).Nonempty) :
    ∃ i ∈ D, ∃ B ⊆ A i, IsCompact B ∧ IsConnected B ∧ ∀ n, (B ∩ F n).Nonempty := by
  classical
  letI : Fintype D := fin.fintype
  by_contra bad
  have miss (i : D) : ∃ s : Finset ℕ, ¬ ∃ C ⊆ A i.val, IsConnected C ∧
      (C ∩ F 0).Nonempty ∧ ∀ n ∈ s, (C ∩ F n).Nonempty := by
    apply not_forall.mp
    intro all
    exact bad ⟨i.val,i.property,one_component (ca i.val i.property) F hf all⟩
  choose s hs using miss
  obtain ⟨i,hi,C,sub,conn,zero,visit⟩ := finite (Finset.univ.biUnion s)
  apply hs ⟨i,hi⟩
  refine ⟨C,sub,conn,zero,?_⟩
  intro n hn
  exact visit n (Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,hn⟩)

end Tame.Continuation
