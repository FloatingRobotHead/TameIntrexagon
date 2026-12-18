module

public import MarkerOrder
public import Tame.KnotRay

@[expose] public section

/-!
# Five contacts and an inserted marker

The five lifted times may run in either direction. Retaining the strict
order and a span shorter than a period keeps the image vertices distinct,
including for times that straddle the chosen origin of the period.
-/

namespace Tame.Triangle
open Set Filter Topology

def FiveOrder (p : Fin 5 → ℝ) : Prop :=
  (StrictMono p ∧ p 4 < p 0 + 1) ∨ (StrictAnti p ∧ p 0 < p 4 + 1)

variable {p : Fin 5 → ℝ}

theorem FiveOrder.stable (h : FiveOrder p) : ∀ᶠ q in 𝓝 p, FiveOrder q := by
  have keep : ∀ᶠ q in 𝓝 p, ∀ i j, p i < p j → q i < q j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : p i < p j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt lt).mono fun _ hl _ => hl
    exact Eventually.of_forall fun _ hl => (lt hl).elim
  have width {i j : Fin 5} (lt : p i < p j + 1) : ∀ᶠ q in 𝓝 p, q i < q j + 1 :=
    (continuous_apply i).continuousAt.eventually_lt
      ((continuous_apply j).add continuous_const).continuousAt lt
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · filter_upwards [keep,width span] with q hq hw
    exact Or.inl ⟨fun _ _ ij => hq _ _ (inc ij),hw⟩
  · filter_upwards [keep,width span] with q hq hw
    exact Or.inr ⟨fun _ _ ij => hq _ _ (dec ij),hw⟩

theorem FiveOrder.injective (h : FiveOrder p) (K : Knot) : Function.Injective (K.curve ∘ p) := by
  have sep (i j : Fin 5) (ij : i < j) : K.curve (p i) ≠ K.curve (p j) := by
    rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
    · exact Ray.knot_distinct K (inc ij)
        ((inc.monotone (show j ≤ 4 by omega)).trans_lt
          (span.trans_le (add_le_add_left (inc.monotone (Fin.zero_le i)) 1)))
    · exact (Ray.knot_distinct K (dec ij)
        ((dec.antitone (Fin.zero_le i)).trans_lt
          (span.trans_le (add_le_add_left (dec.antitone (show j ≤ 4 by omega)) 1)))).symm
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun gt => sep j i gt eq.symm))
    (le_of_not_gt (fun lt => sep i j lt eq))

theorem FiveOrder.marked {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 1) (p 2)) :
    MarkerOrder (p 0) (p 1) m (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inl ⟨inc (by decide),insertion.1,insertion.2,inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (1 : Fin 5) < 2))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),insertion.1,insertion.2,dec (by decide),span⟩

theorem FiveOrder.before {m : ℝ} (h : FiveOrder p) (insertion : m ∈ uIoo (p 0) (p 1)) :
    MarkerOrder (p 0) m (p 1) (p 2) (p 3) (p 4) := by
  rcases h with ⟨inc,span⟩ | ⟨dec,span⟩
  · rw [uIoo_of_lt (inc (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inl ⟨insertion.1,insertion.2,inc (by decide),inc (by decide),inc (by decide),span⟩
  · rw [uIoo_of_gt (dec (by decide : (0 : Fin 5) < 1))] at insertion
    exact Or.inr ⟨dec (by decide),dec (by decide),dec (by decide),insertion.1,insertion.2,span⟩

end Tame.Triangle
