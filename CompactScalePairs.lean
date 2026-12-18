module

public import ScalePairs
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Comparing scales in a single local coordinate system

One cluster point admits arbitrarily large fixed gaps with infinitely
many pairs in each neighborhood. The coordinate system, slope bounds
and neighborhood may all be chosen *after* the point. The limits of
the two selected sequences lie in that neighborhood and can differ.
-/
namespace Tame.Triangle
open Filter Topology Set

variable {X : Type*} [TopologicalSpace X] {s : Set X} {u : ℕ → X}

theorem compact_repeated_gap (hs : IsCompact s) (hu : ∀ᶠ n in atTop, u n ∈ s) :
    ∃ x ∈ s, ∀ V ∈ 𝓝 x, ∀ J : ℕ, ∃ g > J, ∃ᶠ n in atTop, u n ∈ V ∧ u (n+g) ∈ V := by
  classical
  by_contra deny
  have fail (x) (hx : x ∈ s) :
      ∃ V ∈ 𝓝 x, ∃ J : ℕ, ¬ ∃ g > J, ∃ᶠ n in atTop, u n ∈ V ∧ u (n+g) ∈ V := by
    obtain ⟨V,hV⟩ := not_forall.mp (fun h => deny ⟨x,hx,h⟩)
    obtain ⟨ok,bad⟩ := Classical.not_imp.mp hV
    exact ⟨V,ok,not_forall.mp bad⟩
  choose! V hv J bad using fail
  obtain ⟨I,hI,cover⟩ := hs.elim_nhds_subcover V hv
  obtain ⟨N,late⟩ := eventually_atTop.mp hu
  have label (n : ℕ) : ∃ a : ↥I, u (max N n) ∈ V a := by
    obtain ⟨a,ha,ok⟩ := mem_iUnion₂.mp (cover (late _ (le_max_left N n)))
    exact ⟨⟨a,ha⟩,ok⟩
  choose color hc using label
  obtain ⟨i,g,a,mi,big,same⟩ := repeated_gap color N (I.sup J)
  apply bad a (hI _ a.property)
  refine ⟨g,(Finset.le_sup a.property).trans_lt big,frequently_atTop.mpr fun n => ?_⟩
  obtain ⟨low,left,right⟩ := same n
  have first := hc (i n)
  have second := hc (i n + g)
  rw [max_eq_right low,left] at first
  rw [max_eq_right (low.trans (Nat.le_add_right _ _)),right] at second
  exact ⟨i n,mi.id_le n,first,second⟩

private def sample (n : ℕ) := 2^n - 1

private theorem sample_step (n : ℕ) : sample n + 1 = 2^n :=
  Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))

private theorem sample_mono : StrictMono sample := by
  intro m n lt
  have le := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
  rw [← sample_step m,← sample_step n] at le
  exact Nat.lt_of_succ_lt_succ le

private theorem sample_rate (H : ℝ) (n g : ℕ) :
    H / ((sample (n+g) : ℝ) + 1) = (H / ((sample n : ℝ) + 1)) / 2^g := by
  have e (k) : (sample k : ℝ) + 1 = 2^k := by exact_mod_cast sample_step k
  rw [e,e,pow_add,div_div]

private theorem paired_ratio {c C b r q : ℝ} {g : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hb : 0 < b) (hbig : C / c < (2:ℝ)^g)
    (hr : c * b < r ∧ r < C * b) (hq : c * (b / 2^g) < q ∧ q < C * (b / 2^g)) :
    0 < r ∧ (c / (2:ℝ)^g) / C < q / r ∧ q / r < 1 := by
  have far : C / (2:ℝ)^g < c := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hc).mp hbig
  have pos := (mul_pos hc hb).trans hr.1
  have shift (z : ℝ) : z * (b / 2^g) = (z / 2^g) * b := by field_simp
  rw [shift,shift] at hq
  refine ⟨pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_one pos).mpr ?_⟩
  · calc
      ((c / (2:ℝ)^g) / C) * r < ((c / (2:ℝ)^g) / C) * (C * b) :=
        mul_lt_mul_of_pos_left hr.2 (by positivity)
      _ = (c / (2:ℝ)^g) * b := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
      _ < q := hq.1
  · exact hq.2.trans ((mul_lt_mul_of_pos_right far hb).trans hr.1)

theorem compact_scale_pairs [RegularSpace X] [FirstCountableTopology X]
    (hs : IsCompact s) (hu : ∀ᶠ n in atTop, u n ∈ s) :
    ∃ x ∈ s, MapClusterPt x atTop u ∧
      ∀ V ∈ 𝓝 x, ∀ {c C μ₀ : ℝ} {q r : ℕ → ℝ},
      0 < c → 0 < C → 0 < μ₀ →
      (∀ᶠ n : ℕ in atTop, u n ∈ V → c * (μ₀ / ((n : ℝ) + 1)) < r n ∧ r n < q n ∧
        q n < C * (μ₀ / ((n : ℝ) + 1))) →
      ∃ (i k : ℕ → ℕ) (a b : X) (d : ℝ), StrictMono i ∧ StrictMono k ∧ 0 < d ∧
        a ∈ s ∩ V ∧ b ∈ s ∩ V ∧ Tendsto (u ∘ i) atTop (𝓝 a) ∧ Tendsto (u ∘ k) atTop (𝓝 b) ∧
        ∀ n, i n < k n ∧ u (i n) ∈ V ∧ u (k n) ∈ V ∧
          0 < r (i n) ∧ d < q (k n) / r (i n) ∧ q (k n) / r (i n) < 1 := by
  obtain ⟨x,hx,returns⟩ := compact_repeated_gap (u := u ∘ sample) hs
    (sample_mono.tendsto_atTop.eventually hu)
  refine ⟨x,hx,mapClusterPt_iff_frequently.mpr ?_,?_⟩
  · intro V hV
    obtain ⟨g,_,often⟩ := returns V hV 0
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,hit,_⟩ := frequently_atTop.mp often N
    exact ⟨sample n,hn.trans (sample_mono.id_le n),hit⟩
  intro V hV c C μ₀ q r hc hC hμ bound
  obtain ⟨W,hw,closed,sub⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨N,late⟩ := eventually_atTop.mp (hu.and bound)
  obtain ⟨J,big⟩ := pow_unbounded_of_one_lt (C / c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨g,gap,often⟩ := returns W hw J
  obtain ⟨φ,mono,hit⟩ := extraction_of_frequently_atTop
    (often.and_eventually (eventually_ge_atTop N))
  let i n := sample (φ n)
  let k n := sample (φ n + g)
  have mi : StrictMono i := sample_mono.comp mono
  have mk : StrictMono k := sample_mono.comp (fun _ _ h => Nat.add_lt_add_right (mono h) _)
  have lt (n) : i n < k n :=
    sample_mono (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt gap))
  have left (n) : N ≤ i n := (hit n).2.trans (sample_mono.id_le _)
  have right (n) : N ≤ k n := (left n).trans (lt n).le
  have both (n) : (u (i n),u (k n)) ∈ (s ∩ W) ×ˢ (s ∩ W) :=
    ⟨⟨(late _ (left n)).1,(hit n).1.1⟩,⟨(late _ (right n)).1,(hit n).1.2⟩⟩
  have compact := hs.inter_right closed
  obtain ⟨y,hy,ψ,mono',converges⟩ := (compact.prod compact).tendsto_subseq
    (x := fun n => (u (i n),u (k n))) both
  refine ⟨i ∘ ψ,k ∘ ψ,y.1,y.2,(c / (2:ℝ)^g) / C,mi.comp mono',mk.comp mono',
    by positivity,⟨hy.1.1,sub hy.1.2⟩,⟨hy.2.1,sub hy.2.2⟩,
    converges.fst_nhds,converges.snd_nhds,fun n => ?_⟩
  have vi := sub (both (ψ n)).1.2
  have vk := sub (both (ψ n)).2.2
  obtain ⟨rlo,ri,qi⟩ := (late _ (left (ψ n))).2 vi
  obtain ⟨rhi,rk,qk⟩ := (late _ (right (ψ n))).2 vk
  have rate : μ₀ / ((k (ψ n) : ℝ) + 1) = (μ₀ / ((i (ψ n) : ℝ) + 1)) / 2^g :=
    sample_rate μ₀ _ g
  rw [rate] at rhi qk
  refine ⟨lt _,vi,vk,paired_ratio hc hC ?_ ?_ ⟨rlo,ri.trans qi⟩ ⟨rhi.trans rk,qk⟩⟩
  · positivity
  · exact big.trans_le (pow_le_pow_right₀ (by norm_num) gap.le)

end Tame.Triangle
