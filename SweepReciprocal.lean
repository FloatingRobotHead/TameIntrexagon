module

public import ReciprocalArray
public import Seamed
public import SweepScalePairs

@[expose] public section

/-!
# Exact reciprocal scales in the choice of a shape array

The explicit triple_shapes_ratio proof and Reciprocal predicate use the
parallel ReciprocalArray construction. We retain the exact denominator
so that paired records have a fixed dyadic ratio and their slope ratio
converges strictly inside the unit interval.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

theorem triple_shapes_spaced {a : ℝ} (ha : 0 < a) :
    ∃ (q : ℕ → Shape) (p : ℕ → ℝ) (μ κ : ℕ → ℕ → ℝ),
      (∀ n, (q n).Safe a) ∧
      (∀ m n k, (q (cell m n k)).p = p m ∧ (q (cell m n k)).μ = μ m n ∧
        (q (cell m n k)).κ.val = κ m n) ∧
      Tendsto p atTop (𝓝 0) ∧ (∀ m, Tendsto (μ m) atTop (𝓝 0)) ∧
      (∀ m n, κ m n ≤ (μ m n)^2) ∧ (∀ m n, μ m n ≤ (p m)^2) ∧
      (∀ m, μ m = rate ((p m)^2)) := by
  let B := min (a/2) (1/4)
  have hB : 0 < B := lt_min (half_pos ha) (by norm_num)
  let p := rate B
  let μ (m : ℕ) := rate (p m ^ 2)
  let κ (m n : ℕ) := μ m n ^ 2
  have pp (m) : 0 < p m := rate_pos hB m
  have bp (m) : p m ≤ B := div_le_self hB.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have pa (m) : p m < a := ((bp m).trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have ph (m) : p m < 1/2 := ((bp m).trans (min_le_right _ _)).trans_lt (by norm_num)
  have pm (m n) : 0 < μ m n := rate_pos (sq_pos_of_pos (pp m)) n
  have bm (m n) : μ m n ≤ p m ^ 2 :=
    div_le_self (sq_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have small (m n) : 2 * μ m n < p m := by
    linarith [bm m n, mul_lt_mul_of_pos_right (ph m) (pp m)]
  have kp (m n) : κ m n < p m := by
    have h : μ m n < p m := by linarith [pm m n,small m n]
    have low : μ m n < 1 := h.trans ((ph m).trans (by norm_num))
    exact (show μ m n ^ 2 < μ m n by
      rw [sq]
      exact mul_lt_of_lt_one_right (pm m n) low).trans h
  let shape (m n : ℕ) : Shape :=
    ⟨p m,μ m n,κ m n,sq_nonneg _,((kp m n).trans ((ph m).trans (by norm_num))).le⟩
  have safe (m n) : (shape m n).Safe a :=
    ⟨⟨pp m,pa m⟩,ph m,pm m n,small m n,
      ⟨sq_pos_of_pos (pm m n),(kp m n).trans (pa m)⟩,(kp m n).trans (ph m)⟩
  let q (j : ℕ) := shape (Nat.unpair j).1 (Nat.unpair (Nat.unpair j).2).1
  refine ⟨q,p,μ,κ,fun _ => safe _ _,?_,rate_tendsto _,fun _ => rate_tendsto _,
    fun _ _ => le_rfl,bm,fun _ => rfl⟩
  intro m n k
  simp [cell,q,shape]

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)}

theorem Reciprocal.spaced_pairs {A : ScaleArray K L} (h : A.Reciprocal) (m : ℕ)
    {α : Type*} [Finite α] (color : ℕ → α) {c C : ℝ} {q r : ℕ → ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (bound : ∀ᶠ n in atTop, c * A.μ m n < r n ∧ r n < q n ∧ q n < C * A.μ m n) :
    ∃ i k a g d, Triangle.SpacedPairs color (A.μ m) q r i k a g d :=
  Triangle.spaced_pairs color hc hC (sq_pos_of_pos (A.sizes m 0).1)
    (fun n => congrFun (h m) n) bound

end ScaleArray
end
end Tame.Ray.Box
