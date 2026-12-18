module
public import StarSkeleton

/-!
# Connectedness and exactness of the nerve

A partition of the vertices gives two open unions covering the space.
Connectedness produces an intersection across the partition, hence an
edge. Transition bits on a relabeled family pull back along the inverse
equivalence of labels.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V I : Type}

theorem CoversExact.reindex {U : V → Set X} (h : CoversExact U) (e : I ≃ V) :
    CoversExact (U ∘ e) := by
  intro k diag cycle
  let f := fun i j => k (e.symm i) (e.symm j)
  have cf (i j l : V) (meet : (U i ∩ U j ∩ U l).Nonempty) :
      f i j + f j l = f i l :=
    cycle (e.symm i) (e.symm j) (e.symm l) (by simpa using meet)
  obtain ⟨b,hb⟩ := h f (fun i => diag _) cf
  refine ⟨b ∘ e,fun i j meet => ?_⟩
  simpa [f] using hb (e i) (e j) meet

namespace Skeleton.Nerve
variable {S : Skeleton}

theorem exact_of_equiv {U : V → Set X} (e : Fin S.v ≃ V)
    (h : S.Nerve (U ∘ e)) (ex : CoversExact U) : S.AllExact :=
  S.nerve_exact _ h (ex.reindex e)

theorem joined [TopologicalSpace X] [ConnectedSpace X] {U : Fin S.v → Set X}
    (h : S.Nerve U) (op : ∀ v, IsOpen (U v)) (cov : ∀ x, ∃ v, x ∈ U v) : S.VertexJoined := by
  obtain ⟨x,_⟩ := exists_mem_of_nonempty X
  obtain ⟨v,_⟩ := cov x
  refine ⟨v,connected_by_cuts _ _ ?_⟩
  let group (s : Set (Fin S.v)) := ⋃ i ∈ s, U i
  have opened (s) : IsOpen (group s) := isOpen_iUnion fun i => isOpen_iUnion fun _ => op i
  have used (s) (ne : s.Nonempty) : (univ ∩ group s).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨y,hy,_⟩ := (h.pairs i i).mpr (Or.inl rfl)
    exact ⟨y,mem_univ _,mem_iUnion₂.mpr ⟨i,hi,hy⟩⟩
  intro s a b
  have covered : univ ⊆ group s ∪ group sᶜ := by
    intro y _
    obtain ⟨i,hi⟩ := cov y
    by_cases mem : i ∈ s
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,mem,hi⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,mem,hi⟩)
  obtain ⟨y,_,p,q⟩ := isPreconnected_univ _ _ (opened s) (opened sᶜ) covered
    (used s a) (used sᶜ b)
  obtain ⟨i,hi,yi⟩ := mem_iUnion₂.mp p
  obtain ⟨j,hj,yj⟩ := mem_iUnion₂.mp q
  exact ⟨i,hi,j,hj,((h.pairs i j).mp ⟨y,yi,yj⟩).resolve_left (fun e => hj (e ▸ hi))⟩

end Skeleton.Nerve
end
end WeakSakuma.Terminal
end
