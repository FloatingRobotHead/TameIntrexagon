module
public import DoubleBlocks

/-!
# Small faces and the two projections of the double locus

On a face with at most two vertices one coordinate determines the
point. For a map of multiplicity at most two either member of an
ordered double point determines the other one.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V}

theorem pair_small {S : Finset V} (hs : S.card ≤ 2) :
    ∃ L : (V → ℝ) →L[ℝ] ℝ, InjOn L (K.core S) := by
  classical
  have mass (x) (hx : x ∈ K.core S) : ∑ i ∈ S, x i = 1 :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hx.2 i hi)).trans (K.total _ hx.1)
  rcases hs.eq_or_lt with h|h
  · obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨ContinuousLinearMap.proj i,?_⟩
    intro x hx y hy e
    change x i = y i at e
    have same : x i + x j = y i + y j := by
      simpa [ne] using (mass x hx).trans (mass y hy).symm
    rw [e] at same
    funext k
    by_cases mem : k ∈ ({i,j} : Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact e
      exact add_left_cancel same
    exact (hx.2 k mem).trans (hy.2 k mem).symm
  refine ⟨0,?_⟩
  intro x hx y hy _
  funext i
  by_cases mem : i ∈ S
  · have eq : S = {i} := Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr mem) (by rw [Finset.card_singleton]; omega))
    simpa [eq] using (mass x hx).trans (mass y hy).symm
  exact (hx.2 i mem).trans (hy.2 i mem).symm

theorem pair_projections {X : Type} {g : StandardDisk → X} (two : AtMostTwo g)
    (e : StandardDisk ≃ₜ ↥K.points) :
    InjOn Prod.fst (doubleCoords e g) ∧ InjOn Prod.snd (doubleCoords e g) := by
  constructor
  · rintro _ ⟨⟨x,y⟩,⟨xy,hxy⟩,rfl⟩ _ ⟨⟨z,w⟩,⟨zw,hzw⟩,rfl⟩ eq
    obtain rfl : x = z := e.injective (Subtype.ext eq)
    obtain rfl : y = w := two x y w xy zw hxy hzw
    rfl
  rintro _ ⟨⟨x,y⟩,⟨xy,hxy⟩,rfl⟩ _ ⟨⟨z,w⟩,⟨zw,hzw⟩,rfl⟩ eq
  obtain rfl : y = w := e.injective (Subtype.ext eq)
  obtain rfl : x = z := two y x z xy.symm zw.symm hxy.symm hzw.symm
  rfl

end
end WeakSakuma.Position
end
