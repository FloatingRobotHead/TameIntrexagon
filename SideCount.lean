module
public import SakumaIII

/-!
# Counting the two possible signs of a transverse displacement
-/
@[expose] public section
namespace WeakSakuma
open Set Function

theorem side_count {V : Type} [Fintype V] (U : Set V) (s : V → ℝ)
    (n : ∀ i ∈ U, s i ≠ 0) (inj : ∀ i ∈ U, ∀ j ∈ U, 0 < s i * s j → i = j) :
    U.ncard ≤ 2 ∧ (U.ncard = 2 ↔ (∃ i ∈ U, 0 < s i) ∧ ∃ j ∈ U, s j < 0) := by
  let label (i : V) := decide (0 < s i)
  have mono : InjOn label U := by
    intro i hi j hj eq
    apply inj _ hi _ hj
    rcases lt_or_gt_of_ne (n i hi) with p|p <;>
      rcases lt_or_gt_of_ne (n j hj) with q|q
    · exact mul_pos_of_neg_of_neg p q
    · simp [label,p.not_gt,q] at eq
    · simp [label,p,q.not_gt] at eq
    exact mul_pos p q
  have bound : U.ncard ≤ 2 := by
    rw [← mono.ncard_image]
    simpa using ncard_le_ncard (subset_univ (label '' U))
  refine ⟨bound,?_⟩
  constructor
  · intro eq
    have all : label '' U = univ :=
      eq_of_subset_of_ncard_le (subset_univ _) (by rw [mono.ncard_image,eq]; simp)
    obtain ⟨i,hi,p⟩ := show true ∈ label '' U by rw [all]; trivial
    obtain ⟨j,hj,q⟩ := show false ∈ label '' U by rw [all]; trivial
    have a : 0 < s i := by simpa [label] using p
    have b : s j ≤ 0 := by simpa [label] using q
    exact ⟨⟨i,hi,a⟩,j,hj,b.lt_of_ne (n j hj)⟩
  rintro ⟨⟨i,hi,p⟩,j,hj,q⟩
  have ne : i ≠ j := fun e => q.not_gt (e ▸ p)
  exact bound.antisymm ((ncard_pair ne).symm.trans_le
    (ncard_le_ncard (show ({i,j} : Set V) ⊆ U by simp [insert_subset_iff,hi,hj])))

end WeakSakuma
end
