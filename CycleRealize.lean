module
public import CycleParameter

/-!
# Realizing a decomposition of a graph by polygonal circles

Reversing any of the segments is allowed. An intersection point of
two different components would be an endpoint on each, contrary to
the disjointness of the vertex lists.
-/
@[expose] public section
namespace WeakSakuma.SegmentCycle
open Set Function Topology
noncomputable section
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a b : J → E) (ne : ∀ j, a j ≠ b j)
  (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
    x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)

include ne meet in
theorem realize {L : Type} [Fintype L] {n : L → ℕ} [nz : ∀ l, NeZero (n l)]
    (e : ∀ l, Fin (n l) → J) (s : ∀ l, Fin (n l) → E)
    (inj : ∀ l, Injective (s l))
    (dis : ∀ l m, l ≠ m → Disjoint (range (s l)) (range (s m)))
    (cover : ∀ j, ∃ l i, e l i = j) (edges : ∀ l, Injective (e l))
    (ends : ∀ l i, (a (e l i) = s l i ∧ b (e l i) = s l (i+1)) ∨
      (b (e l i) = s l i ∧ a (e l i) = s l (i+1))) :
    ∃ γ : L → T → E, (∀ i, IsEmbedding (γ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ j, segment ℝ (a j) (b j)) = ⋃ i, range (γ i) := by
  have seg (l i) : segment ℝ (a (e l i)) (b (e l i)) =
      segment ℝ (s l i) (s l (i+1)) := by
    rcases ends l i with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]
    rw [u,v,segment_symm]
  have mem (l i x) (hx : x = a (e l i) ∨ x = b (e l i)) : x = s l i ∨ x = s l (i+1) := by
    rcases ends l i with ⟨u,v⟩|⟨u,v⟩
    · rwa [← u,← v]
    rw [← u,← v,or_comm]
    exact hx
  have one (l) : ∃ γ : T → E, IsEmbedding γ ∧
      range γ = ⋃ i, segment ℝ (a (e l i)) (b (e l i)) := by
    simp only [seg]
    refine circle (s l) ?_ (inj l) ?_
    · intro i eq
      apply ne (e l i)
      rcases ends l i with ⟨u,v⟩|⟨u,v⟩
      · exact u.trans (eq.trans v.symm)
      exact v.trans (eq.symm.trans u.symm)
    · intro i j d x hi hj
      exact mem _ _ _ (meet _ _ (mt (@edges l i j) d) x
        (by rwa [seg]) (by rwa [seg]))
  choose γ emb im using one
  refine ⟨γ,emb,?_,?_⟩
  · intro l m d
    rw [im,im]
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have vert (k r y) (h : y = a (e k r) ∨ y = b (e k r)) : y ∈ range (s k) := by
      rcases mem k r y h with t|t
      · exact ⟨r,t.symm⟩
      exact ⟨r+1,t.symm⟩
    have diff : e l i ≠ e m j := by
      intro eq
      exact Set.disjoint_left.mp (dis l m d) (vert l i _ (.inl rfl))
        (vert m j _ (.inl (congrArg a eq)))
    exact Set.disjoint_left.mp (dis l m d) (vert l i x (meet _ _ diff x hi hj))
      (vert m j x (meet _ _ diff.symm x hj hi))
  refine subset_antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun l => ?_)
  · obtain ⟨l,i,rfl⟩ := cover j
    exact subset_iUnion_of_subset l ((im l).symm ▸ subset_iUnion
      (fun r => segment ℝ (a (e l r)) (b (e l r))) i)
  rw [im]
  exact iUnion_subset fun i => subset_iUnion (fun j => segment ℝ (a j) (b j)) (e l i)

end
end WeakSakuma.SegmentCycle
end
