module
public import FlatCover
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {n : ℕ}

theorem FlatCover.mono (h : FlatCover S n) (s : T ⊆ S) : FlatCover T n := by
  obtain ⟨A,f,b,c⟩ := h
  exact ⟨A,f,b,fun x hx => c x (s hx)⟩

theorem FlatCover.union (h : FlatCover S n) (g : FlatCover T n) : FlatCover (S ∪ T) n := by
  obtain ⟨A,f,b,c⟩ := h
  obtain ⟨B,e,d,k⟩ := g
  refine ⟨A ∪ B,f.union e,fun a ha => ha.elim (b a) (d a),?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨a,m,p⟩ := c x hx
    exact ⟨a,.inl m,p⟩
  obtain ⟨a,m,p⟩ := k x hx
  exact ⟨a,.inr m,p⟩

theorem flatCover_iUnion {ι : Type} [Finite ι] {s : ι → Set E}
    (h : ∀ i, FlatCover (s i) n) : FlatCover (⋃ i, s i) n := by
  unfold FlatCover at h
  choose A f b c using h
  refine ⟨⋃ i, A i,finite_iUnion f,?_,?_⟩
  · intro a ha
    obtain ⟨i,m⟩ := mem_iUnion.mp ha
    exact b i a m
  intro x hx
  obtain ⟨i,m⟩ := mem_iUnion.mp hx
  obtain ⟨a,r,p⟩ := c i x m
  exact ⟨a,mem_iUnion.mpr ⟨i,r⟩,p⟩

end
end WeakSakuma
end
