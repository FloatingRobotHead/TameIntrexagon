module

public import ConeArray
public import Shape

@[expose] public section

/-!
# Nested scales for the two levels and the model parameters

Along the last index the shape and rear level are fixed while the front
level tends to zero. The middle index then lets μ tend to zero at fixed p.
The outer index lets p and the rear level tend to zero.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def cell (m n k : ℕ) := Nat.pair m (Nat.pair n k)

def tripleLevels (H : ℝ) := arrayLevels H

@[simp] theorem tripleLevels_first (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) false = rate H (Nat.pair n k) :=
  arrayLevels_first _ _ _

@[simp] theorem tripleLevels_second (H : ℝ) (m n k : ℕ) :
    tripleLevels H (cell m n k) true = rate H m :=
  arrayLevels_second _ _ _

theorem pair_rate_tendsto (H : ℝ) (n : ℕ) :
    Tendsto (fun k => rate H (Nat.pair n k)) atTop (𝓝 0) :=
  (rate_tendsto H).comp (tendsto_atTop_mono (Nat.right_le_pair n) tendsto_id)

theorem triple_shapes {a : ℝ} (ha : 0 < a) :
    ∃ (q : ℕ → Shape) (p : ℕ → ℝ) (μ κ : ℕ → ℕ → ℝ),
      (∀ n, (q n).Safe a) ∧
      (∀ m n k, (q (cell m n k)).p = p m ∧ (q (cell m n k)).μ = μ m n ∧
        (q (cell m n k)).κ.val = κ m n) ∧
      Tendsto p atTop (𝓝 0) ∧ (∀ m, Tendsto (μ m) atTop (𝓝 0)) ∧
      (∀ m n, κ m n ≤ (μ m n)^2) ∧ (∀ m n, μ m n ≤ (p m)^2) := by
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
    fun _ _ => le_rfl,bm⟩
  intro m n k
  simp [cell,q,shape]

end
end Tame.Ray.Box
