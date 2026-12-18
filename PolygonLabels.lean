module

public import ArrayEnds

@[expose] public section

/-!
# The edge labels of a plane through polygon vertices

General position forces any two distinct edges contained in a plane
to share a vertex. For polygons of length at least four, no third
edge can meet both ends of an adjacent pair.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

def VertexGeneralPosition {n : ℕ} (v : Fin (n+3) → Space) : Prop :=
  ∀ P : Set Space, IsPlane P → ∀ i j k l : Fin (n+3),
    v i ∈ P → v j ∈ P → v k ∈ P → v l ∈ P →
      i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l

private theorem next_label {n : ℕ} (i : Fin (n+3)) :
    (i+1).val = i.val + 1 ∨ ((i+1).val = 0 ∧ i.val + 1 = n+3) := by
  rw [Fin.val_add_one]
  split
  · next h => right; simp [h]
  exact Or.inl rfl

theorem VertexGeneralPosition.two_edges {n : ℕ} {v : Fin (n+3) → Space}
    (gp : VertexGeneralPosition v) (hn : 0 < n) {P : Set Space} (hp : IsPlane P) :
    ∃ j : Fin (n+3), ∀ i : Fin (n+3), v i ∈ P → v (i+1) ∈ P → i = j ∨ i = j+1 := by
  let hit (i : Fin (n+3)) := v i ∈ P ∧ v (i+1) ∈ P
  have step (i : Fin (n+3)) : i ≠ i+1 := by
    have h := next_label i
    omega
  have meet (i j) (hi : hit i) (hj : hit j) : i = j ∨ i = j+1 ∨ i+1 = j := by
    rcases gp P hp i (i+1) j (j+1) hi.1 hi.2 hj.1 hj.2 with e|e|e|e|e|e
    · exact (step i e).elim
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact .inl (add_right_cancel e)
    exact (step j e).elim
  by_cases pair : ∃ j, hit j ∧ hit (j+1)
  · obtain ⟨j,hj,hk⟩ := pair
    refine ⟨j,fun i hi hi' => ?_⟩
    rcases meet i j ⟨hi,hi'⟩ hj with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    rcases meet i (j+1) ⟨hi,hi'⟩ hk with f|f|f
    · exact Or.inr f
    · have a := next_label i
      have b := next_label j
      have c := next_label (j+1)
      omega
    exact Or.inl (add_right_cancel f)
  by_cases some : ∃ j, hit j
  · obtain ⟨j,hj⟩ := some
    refine ⟨j,fun i hi hi' => ?_⟩
    rcases meet i j ⟨hi,hi'⟩ hj with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    exact (pair ⟨i,⟨hi,hi'⟩,e.symm ▸ hj⟩).elim
  exact ⟨0,fun i hi hi' => (some ⟨i,hi,hi'⟩).elim⟩

end
end Tame.Ray.Box
