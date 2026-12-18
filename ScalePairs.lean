module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Repeated labels at comparable scales

An entire finite block of equally spaced labels repeats infinitely often.
Two positions in the repeated block have the same label. This keeps the
index gap fixed and gives a uniform positive lower bound for the slope
ratio even on further subsequences.
-/
namespace Tame.Triangle
open Filter

theorem repeated_gap {α : Type*} [Finite α] (color : ℕ → α) (N J : ℕ) :
    ∃ (i : ℕ → ℕ) (g : ℕ) (a : α), StrictMono i ∧ J < g ∧
      ∀ n, N ≤ i n ∧ color (i n) = a ∧ color (i n + g) = a := by
  classical
  letI := Fintype.ofFinite α
  let B := Fin (Fintype.card α + 1)
  let line (n : ℕ) (p : B) := color (n + p.val * (J + 1))
  have recurs : ∃ᶠ n in atTop, ∃ pattern : B → α, line n = pattern :=
    Frequently.of_forall fun n => ⟨line n,rfl⟩
  obtain ⟨pattern,recur⟩ := frequently_exists.mp recurs
  obtain ⟨φ,mono,hit⟩ := extraction_of_frequently_atTop
    (recur.and_eventually (eventually_ge_atTop N))
  obtain ⟨p,q,lt,eq⟩ : ∃ p q : B, p < q ∧ pattern p = pattern q := by
    have big : Fintype.card α < Fintype.card B := by simp [B]
    obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt pattern big
    rcases ne.lt_or_gt with h|h
    · exact ⟨u,v,h,same⟩
    · exact ⟨v,u,h,same.symm⟩
  have val : p.val < q.val := lt
  have le : p.val * (J+1) + (J+1) ≤ q.val * (J+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ val
  refine ⟨fun n => φ n + p.val * (J+1), q.val*(J+1) - p.val*(J+1), pattern p,
    fun _ _ h => Nat.add_lt_add_right (mono h) _, by omega, ?_⟩
  intro n
  obtain ⟨e,low⟩ := hit n
  refine ⟨low.trans (Nat.le_add_right _ _),congrFun e p,?_⟩
  have add : φ n + p.val * (J+1) + (q.val*(J+1)-p.val*(J+1)) = φ n + q.val*(J+1) := by
    omega
  rw [add]
  exact (congrFun e q).trans eq.symm

theorem scale_pairs {α : Type*} [Finite α] (color : ℕ → α)
    {c C μ₀ : ℝ} {q r : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C) (hμ : 0 < μ₀)
    (bound : ∀ᶠ n in atTop, c * (μ₀ / 2^n) < r n ∧ r n < q n ∧ q n < C * (μ₀ / 2^n)) :
    ∃ (i k : ℕ → ℕ) (a : α) (d : ℝ), StrictMono i ∧ StrictMono k ∧ 0 < d ∧
      ∀ n, i n < k n ∧ color (i n) = a ∧ color (k n) = a ∧
        0 < r (i n) ∧ d < q (k n) / r (i n) ∧ q (k n) / r (i n) < 1 := by
  obtain ⟨N,late⟩ := eventually_atTop.mp bound
  obtain ⟨J,big⟩ := pow_unbounded_of_one_lt (C / c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨i,g,a,mono,gap,same⟩ := repeated_gap color N J
  have far : C / (2:ℝ)^g < c := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hc).mp (big.trans_le (pow_le_pow_right₀ (by norm_num) gap.le))
  let d := (c / (2:ℝ)^g) / C
  have dpos : 0 < d := by unfold d; positivity
  refine ⟨i,fun n => i n + g,a,d,mono,fun _ _ h => Nat.add_lt_add_right (mono h) _,dpos,?_⟩
  intro n
  obtain ⟨low,ci,ck⟩ := same n
  have lt : i n < i n + g := by omega
  obtain ⟨rlo,ri,qi⟩ := late (i n) low
  obtain ⟨rhi,rk,qk⟩ := late (i n + g) (low.trans lt.le)
  let b := μ₀ / 2^(i n)
  have bpos : 0 < b := by unfold b; positivity
  have step (t : ℝ) : t * (μ₀ / 2^(i n + g)) = (t / 2^g) * b := by
    rw [pow_add]
    unfold b
    field_simp
  rw [step] at qk rhi
  have pos := (mul_pos hc bpos).trans rlo
  refine ⟨lt,ci,ck,pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_one pos).mpr ?_⟩
  · calc
      d * r (i n) < d * (C * b) := mul_lt_mul_of_pos_left (ri.trans qi) dpos
      _ = (c / (2:ℝ)^g) * b := by rw [← mul_assoc]; exact congrArg (· * b) (div_mul_cancel₀ _ hC.ne')
      _ < q (i n + g) := rhi.trans rk
  · exact qk.trans ((mul_lt_mul_of_pos_right far bpos).trans rlo)


/-- The middle scale used by the array is reciprocal. The subsequence
indexed by 2^j − 1 realizes the dyadic scales exactly. -/
theorem reciprocal_scale_pairs {α : Type*} [Finite α] (color : ℕ → α)
    {c C μ₀ : ℝ} {q r : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C) (hμ : 0 < μ₀)
    (bound : ∀ᶠ n : ℕ in atTop, c * (μ₀ / ((n : ℝ) + 1)) < r n ∧ r n < q n ∧
      q n < C * (μ₀ / ((n : ℝ) + 1))) :
    ∃ (i k : ℕ → ℕ) (a : α) (d : ℝ), StrictMono i ∧ StrictMono k ∧ 0 < d ∧
      ∀ n, i n < k n ∧ color (i n) = a ∧ color (k n) = a ∧
        0 < r (i n) ∧ d < q (k n) / r (i n) ∧ q (k n) / r (i n) < 1 := by
  let u (n : ℕ) := 2^n - 1
  have step (n) : u n + 1 = 2^n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
  have mono : StrictMono u := by
    intro m n lt
    have le := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
    rw [← step m,← step n] at le
    exact Nat.lt_of_succ_lt_succ le
  have sub : ∀ᶠ n in atTop, c * (μ₀ / 2^n) < (r ∘ u) n ∧ (r ∘ u) n < (q ∘ u) n ∧
      (q ∘ u) n < C * (μ₀ / 2^n) := by
    filter_upwards [mono.tendsto_atTop.eventually bound] with n h
    have e : (u n : ℝ) + 1 = 2^n := by exact_mod_cast step n
    rwa [e] at h
  obtain ⟨i,k,a,d,mi,mk,hd,rel⟩ := scale_pairs (color ∘ u) hc hC hμ sub
  refine ⟨u ∘ i,u ∘ k,a,d,mono.comp mi,mono.comp mk,hd,fun n => ?_⟩
  exact ⟨mono (rel n).1,(rel n).2⟩

end Tame.Triangle
