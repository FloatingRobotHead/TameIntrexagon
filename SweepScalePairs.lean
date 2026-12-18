module

public import ScalePairs
public import RatioSlice
public import Mathlib.Topology.Sequences
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Repeated labels at comparable scales

The repeated_gap argument comes from the parallel ScalePairs proof.
An entire finite block of equally spaced labels repeats infinitely often.
Two positions in the repeated block have the same label. This keeps the
index gap fixed and gives a uniform positive lower bound for the slope
ratio even on further subsequences.
-/
namespace Tame.Triangle
open Filter Set Topology

/-- In the original indexing, the second scale is an exact dyadic
fraction of the first. The slope ratio has a nonzero interior limit. -/
structure SpacedPairs {α : Type*} (color : ℕ → α) (μ q r : ℕ → ℝ)
    (i k : ℕ → ℕ) (a : α) (g : ℕ) (d : ℝ) : Prop where
  first : StrictMono i
  second : StrictMono k
  gap : 0 < g
  order : ∀ n, i n < k n
  label : ∀ n, color (i n) = a ∧ color (k n) = a
  exactScale : ∀ n, μ (k n) = μ (i n) / 2^g
  pos : ∀ n, 0 < r (i n)
  interior : d ∈ Ioo (0:ℝ) 1
  limit : Tendsto (fun n => q (k n) / r (i n)) atTop (𝓝 d)

private theorem dyadic_repeats {α : Type*} [Finite α] (color : ℕ → α)
    {μ : ℕ → ℝ} {b : ℝ} (rate : ∀ n, μ n = b / ((n:ℝ)+1)) (N J : ℕ) :
    ∃ (i k : ℕ → ℕ) (a : α) (g : ℕ), StrictMono i ∧ StrictMono k ∧ J < g ∧
      ∀ n, N ≤ i n ∧ i n < k n ∧ color (i n) = a ∧ color (k n) = a ∧
        μ (k n) = μ (i n) / 2^g := by
  let u (n : ℕ) := 2^n - 1
  have step (n) : u n + 1 = 2^n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
  have mono : StrictMono u := by
    intro m n lt
    have le := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
    rw [← step m,← step n] at le
    exact Nat.lt_of_succ_lt_succ le
  have scale (n) : μ (u n) = b / 2^n := by
    rw [rate,show (u n : ℝ) + 1 = 2^n by exact_mod_cast step n]
  obtain ⟨f,g,a,mf,gap,same⟩ := repeated_gap (color ∘ u) N J
  refine ⟨u ∘ f,fun n => u (f n + g),a,g,mono.comp mf,
    fun _ _ lt => mono (Nat.add_lt_add_right (mf lt) _),gap,?_⟩
  intro n
  obtain ⟨low,ci,ck⟩ := same n
  refine ⟨low.trans (mono.id_le _),mono (by omega),ci,ck,?_⟩
  simp only [Function.comp_apply,scale,pow_add]
  field_simp

theorem spaced_pairs {α : Type*} [Finite α] (color : ℕ → α)
    {c C b : ℝ} {μ q r : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (rate : ∀ n, μ n = b / ((n:ℝ)+1))
    (bound : ∀ᶠ n in atTop, c * μ n < r n ∧ r n < q n ∧ q n < C * μ n) :
    ∃ i k a g d, SpacedPairs color μ q r i k a g d := by
  obtain ⟨N,late⟩ := eventually_atTop.mp bound
  obtain ⟨J,big⟩ := pow_unbounded_of_one_lt (2*C / c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨i,k,a,g,mi,mk,gap,same⟩ := dyadic_repeats color rate N J
  have far : C / (2:ℝ)^g < c/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ hc).mp (big.trans_le (pow_le_pow_right₀ (by norm_num) gap.le))
    linarith only [h]
  let e := (c / (2:ℝ)^g) / C
  have epos : 0 < e := by unfold e; positivity
  have rpos (n) : 0 < r (i n) := by
    have hi : 0 < μ (i n) := by rw [rate]; positivity
    exact (mul_pos hc hi).trans (late _ (same n).1).1
  have ratios (n) : q (k n) / r (i n) ∈ Icc e (1/2) := by
    obtain ⟨low,lt,ci,ck,step⟩ := same n
    obtain ⟨rlo,ri,qi⟩ := late (i n) low
    obtain ⟨rhi,rk,qk⟩ := late (k n) (low.trans lt.le)
    have hi : 0 < μ (i n) := by rw [rate]; positivity
    have move (t : ℝ) : t * μ (k n) = (t / 2^g) * μ (i n) := by rw [step]; ring
    rw [move] at qk rhi
    constructor
    · apply (le_div_iff₀ (rpos n)).mpr
      calc
        e * r (i n) ≤ e * (C * μ (i n)) :=
          (mul_lt_mul_of_pos_left (ri.trans qi) epos).le
        _ = (c / (2:ℝ)^g) * μ (i n) := by
          rw [← mul_assoc]; exact congrArg (· * μ (i n)) (div_mul_cancel₀ _ hC.ne')
        _ ≤ q (k n) := (rhi.trans rk).le
    apply (div_le_iff₀ (rpos n)).mpr
    linarith only [qk,mul_lt_mul_of_pos_right far hi,rlo]
  obtain ⟨d,hd,φ,mφ,hφ⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => q (k n) / r (i n)) ratios
  exact ⟨i ∘ φ,k ∘ φ,a,g,d,mi.comp mφ,mk.comp mφ,Nat.zero_lt_of_lt gap,
    fun n => (same (φ n)).2.1,fun n => ⟨(same (φ n)).2.2.1,(same (φ n)).2.2.2.1⟩,
    fun n => (same (φ n)).2.2.2.2,fun n => rpos (φ n),
    ⟨epos.trans_le hd.1,hd.2.trans_lt (by norm_num)⟩,hφ⟩

end Tame.Triangle
