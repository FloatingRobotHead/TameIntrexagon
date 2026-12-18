module

public import ConeReduction
public import PlanarReduction

@[expose] public section

/-!
# Allowed contacts in the forward five-point order

For pairs missing the near hit, simultaneous negative signs can only
occur at the front endpoint and a rear endpoint. Reversing height puts
the front endpoint on the blocked side. The same obstruction removes
the first rear endpoint from the remaining positive pairs.
-/
namespace Tame.Triangle
open Filter Topology

def posIndex : Fin 6 → Fin 5 := ![1,0,3,2,0,4]

private theorem pair_table :
    ∀ i j : Fin 6, i < j → ¬ (i = 1 ∧ j = 4) → ¬ (i = 2 ∧ j = 3) →
    i = 0 ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 3 ∧ (j = 4 ∨ j = 5)) ∨
      (i = 2 ∧ (j = 4 ∨ j = 5)) ∨ ((i = 1 ∨ i = 4) ∧ j = 5) := by decide

theorem canonical_pair {h : ℝ → ℝ} {d : ℝ} {p : Fin 5 → ℝ} {i j : Fin 6}
    (lt : i < j) (front : ¬ (i = 1 ∧ j = 4)) (rear : ¬ (i = 2 ∧ j = 3))
    (hi : ∃ᶠ x in 𝓝 (p (posIndex i)), 0 < Model.orient i * (h x - d))
    (hj : ∃ᶠ x in 𝓝 (p (posIndex j)), 0 < -Model.orient j * (h x - d))
    (block : ∀ r : ℝ, Paired (fun x => r*h x) (r*d) (p 0) (p 2) (p 3) (p 4) →
      ∀ k : Fin 6, (k = i ∨ k = j) → (k = 1 ∨ k = 3) →
        ¬ (∃ᶠ x in 𝓝 (p (posIndex k)), r*d < r*h x)) :
    (i = 0 ∧ (∃ᶠ x in 𝓝 (p 1), h x < d) ∧ Partner false h d (p 0) (p 2) (p 3) (p 4)) ∨
    (i ≠ 0 ∧ i ≠ 3 ∧ j ≠ 3 ∧ ¬ (i = 1 ∧ j = 2) ∧ Paired h d (p 0) (p 2) (p 3) (p 4)) := by
  rcases pair_table i j lt front rear with rfl|⟨rfl,opts⟩|⟨rfl,opts⟩|⟨rfl,opts⟩|⟨opts,rfl⟩
  · refine .inl ⟨rfl,by simpa [posIndex,Model.orient,sub_neg] using hi,?_⟩
    fin_cases j <;> simp [posIndex,Model.orient,Partner,sub_pos] at lt hj ⊢ <;> tauto
  · exfalso
    apply block (-1) _ 1 (.inl rfl) (.inl rfl)
    · simpa [posIndex,Model.orient,sub_neg] using hi
    refine .inl ⟨?_,.inl (by simpa [posIndex,Model.orient,sub_neg] using hi)⟩
    rcases opts with rfl|rfl
    · exact .inr (by simpa [posIndex,Model.orient,sub_neg] using hj)
    exact .inl (by simpa [posIndex,Model.orient,sub_neg] using hj)
  · exfalso
    apply block 1 _ 3 (.inl rfl) (.inr rfl)
    · simpa [posIndex,Model.orient,sub_pos] using hi
    refine .inl ⟨.inl (by simpa [posIndex,Model.orient,sub_pos] using hi),?_⟩
    rcases opts with rfl|rfl
    · exact .inl (by simpa [posIndex,Model.orient,sub_pos] using hj)
    exact .inr (by simpa [posIndex,Model.orient,sub_pos] using hj)
  · refine .inr ⟨by decide,by decide,by rcases opts with rfl|rfl <;> decide,by simp,
      .inl ⟨.inr (by simpa [posIndex,Model.orient,sub_pos] using hi),?_⟩⟩
    rcases opts with rfl|rfl
    · exact .inl (by simpa [posIndex,Model.orient,sub_pos] using hj)
    exact .inr (by simpa [posIndex,Model.orient,sub_pos] using hj)
  rcases opts with rfl|rfl <;>
    exact .inr ⟨by decide,by decide,by decide,by decide,.inr
      ⟨by simpa [posIndex,Model.orient,sub_neg] using hi,
       by simpa [posIndex,Model.orient,sub_pos] using hj⟩⟩

end Tame.Triangle
