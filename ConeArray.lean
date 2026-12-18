module

public import ConeSeries

@[expose] public section

/-!
# A countable array of pairs of positive levels

The rear level stays fixed along each row. The front level decreases
to zero along the row, and both levels decrease to zero on the diagonal.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def rate (H : ℝ) (n : ℕ) := H / ((n : ℝ) + 1)

def arrayLevels (H : ℝ) (n : ℕ) (i : Bool) :=
  if i then rate H (Nat.unpair n).1 else rate H (Nat.unpair n).2

@[simp] theorem arrayLevels_first (H : ℝ) (m k : ℕ) :
    arrayLevels H (Nat.pair m k) false = rate H k := by
  simp [arrayLevels]

@[simp] theorem arrayLevels_second (H : ℝ) (m k : ℕ) :
    arrayLevels H (Nat.pair m k) true = rate H m := by
  simp [arrayLevels]

theorem rate_pos {H : ℝ} (h : 0 < H) (n : ℕ) : 0 < rate H n :=
  div_pos h (by positivity)

theorem rate_tendsto (H : ℝ) : Tendsto (rate H) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => H / ((n:ℝ)+1)) atTop (𝓝 0)
  simpa only [rate, ← mul_div_assoc, mul_one, mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul H

theorem array_injective {H : ℝ} (h : 0 < H) : Function.Injective (arrayLevels H) := by
  have anti : StrictAnti (rate H) := by
    intro m k mk
    exact div_lt_div_of_pos_left h (by positivity) (add_lt_add_left (by exact_mod_cast mk) _)
  intro m n eq
  have e : Nat.unpair m = Nat.unpair n :=
    Prod.ext (anti.injective (congrFun eq true)) (anti.injective (congrFun eq false))
  rw [← Nat.pair_unpair m, ← Nat.pair_unpair n, e]

theorem array_inside {H : ℝ} (h : 0 < H) : ∀ n i, arrayLevels H n i ∈ Ioc 0 H := by
  have mem (k : ℕ) : rate H k ∈ Ioc 0 H :=
    ⟨rate_pos h k, div_le_self h.le (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  intro n i
  cases i <;> exact mem _

theorem array_tiny {H : ℝ} (h : 0 < H) : ArbitrarilySmall (arrayLevels H) := by
  intro ε he
  obtain ⟨n,hn⟩ := ((rate_tendsto H).eventually (gt_mem_nhds (lt_min he h))).exists
  have small : rate H n < ε := hn.trans_le (min_le_left _ _)
  exact ⟨Nat.pair n n,fun i => by cases i <;> simpa using small⟩

end
end Tame.Ray.Box
