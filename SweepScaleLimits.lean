module

public import SweepScalePairs

@[expose] public section

/-!
# Uniform slope bounds and compact records at two comparable scales

Bounds valid after a further extraction from every subsequence are
uniform on the original tail. Apply the dyadic argument to that tail,
before passing to any subsequence of the geometric data. A finite ball
cover adds arbitrarily fine station and parameter information to the
given discrete labels.
-/
namespace Tame.Triangle
open Filter Set Topology Metric

theorem uniform_slope_bounds {μ q r : ℕ → ℝ} (pos : ∀ n, 0 < μ n)
    (sub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (c C : ℝ),
      StrictMono ψ ∧ 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
        c * μ (φ (ψ n)) < r (φ (ψ n)) ∧ r (φ (ψ n)) < q (φ (ψ n)) ∧
        q (φ (ψ n)) < C * μ (φ (ψ n))) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      c * μ n < r n ∧ r n < q n ∧ q n < C * μ n := by
  by_contra bad
  have fail (j : ℕ) : ∃ᶠ n in atTop, ¬ (1 / ((j:ℝ)+1) * μ n < r n ∧
      r n < q n ∧ q n < ((j:ℝ)+2) * μ n) := by
    intro h
    have ok := h.mono fun _ z => not_not.mp z
    have hi : 1 / ((j:ℝ)+1) < (j:ℝ) + 2 := by
      have lo : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg _
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith
    exact bad ⟨_,_,by positivity,hi,ok⟩
  obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently fail
  obtain ⟨ψ,c,C,hψ,hc,_,late⟩ := sub φ hφ
  have lo := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hc
  have hi : ∀ᶠ n : ℕ in atTop, C < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)
  obtain ⟨n,⟨a,b,d⟩,e,f⟩ := (late.and ((hψ.tendsto_atTop.eventually lo).and
    (hψ.tendsto_atTop.eventually hi))).exists
  exact h (ψ n) ⟨(mul_lt_mul_of_pos_right e (pos _)).trans a,b,
    d.trans (mul_lt_mul_of_pos_right (show C < (ψ n:ℝ)+2 by linarith) (pos _))⟩

variable {α X : Type*} [PseudoMetricSpace X] {μ q r : ℕ → ℝ}
  {i k : ℕ → ℕ} {a : α} {g : ℕ} {d : ℝ} {color : ℕ → α}

theorem SpacedPairs.subseq (p : SpacedPairs color μ q r i k a g d)
    {φ : ℕ → ℕ} (mono : StrictMono φ) :
    SpacedPairs color μ q r (i ∘ φ) (k ∘ φ) a g d :=
  ⟨p.first.comp mono,p.second.comp mono,p.gap,fun n => p.order (φ n),
    fun n => p.label (φ n),fun n => p.exactScale (φ n),fun n => p.pos (φ n),
    p.interior,p.limit.comp mono.tendsto_atTop⟩

theorem SpacedPairs.slice (p : SpacedPairs color μ q r i k a g d)
    {v t : ℕ → ℝ} {V T : ℝ} (hV : 0 < V) (hVT : V < T)
    (cv : Tendsto (v ∘ k) atTop (𝓝 V)) (ct : Tendsto (t ∘ i) atTop (𝓝 T)) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 V) ∧ (∀ n, y n < V) ∧
      ∀ᶠ n in atTop, 0 < y n ∧ y n < v (k n) ∧ 0 < v (k n) ∧ v (k n) < t (i n) ∧
        (q (k n) - r (i n)) * v (k n) ∈
          uIoo 0 ((0 - r (i n) * y n) * (t (i n) - v (k n)) / (t (i n) - y n)) := by
  apply exists_ratio_slice (q := q ∘ k) (r := r ∘ i) hV hVT (half_pos p.interior.1) cv ct
  filter_upwards [p.limit.eventually_const_lt (half_lt_self p.interior.1),
    p.limit.eventually_lt_const p.interior.2] with n lo hi
  exact ⟨p.pos n,lo,hi⟩

theorem spaced_near [Finite α] (color : ℕ → α)
    {c C b : ℝ} (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (rate : ∀ n, μ n = b / ((n:ℝ)+1))
    (bound : ∀ᶠ n in atTop, c * μ n < r n ∧ r n < q n ∧ q n < C * μ n)
    (x : ℕ → X) {S : Set X} (compact : IsCompact S) (mem : ∀ᶠ n in atTop, x n ∈ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ i k a g d, SpacedPairs color μ q r i k a g d ∧
      (∀ᶠ n in atTop, dist (x (i n)) (x (k n)) < ε) ∧
      ∃ u ∈ S, ∃ v ∈ S, Tendsto (x ∘ i) atTop (𝓝 u) ∧ Tendsto (x ∘ k) atTop (𝓝 v) := by
  classical
  obtain ⟨t,_,ft,cover⟩ := compact.finite_cover_balls (half_pos he)
  letI := ft.fintype
  obtain ⟨m,hm⟩ := mem.exists
  have chooseCenter (n : ℕ) : ∃ v : t, x n ∈ S → dist (x n) v.val < ε/2 := by
    by_cases h : x n ∈ S
    · obtain ⟨v,hv,hb⟩ := mem_iUnion₂.mp (cover h)
      exact ⟨⟨v,hv⟩,fun _ => hb⟩
    obtain ⟨v,hv,_⟩ := mem_iUnion₂.mp (cover hm)
    exact ⟨⟨v,hv⟩,fun e => (h e).elim⟩
  choose center small using chooseCenter
  obtain ⟨i,k,⟨a,j⟩,g,d,p⟩ := spaced_pairs (fun n => (color n,center n)) hc hC hb rate bound
  have old : SpacedPairs color μ q r i k a g d :=
    ⟨p.first,p.second,p.gap,p.order,fun n =>
      ⟨congrArg Prod.fst (p.label n).1,congrArg Prod.fst (p.label n).2⟩,
      p.exactScale,p.pos,p.interior,p.limit⟩
  have inside := (p.first.tendsto_atTop.eventually mem).and (p.second.tendsto_atTop.eventually mem)
  have near : ∀ᶠ n in atTop, dist (x (i n)) (x (k n)) < ε := by
    filter_upwards [inside] with n hn
    have e : center (i n) = center (k n) :=
      congrArg Prod.snd ((p.label n).1.trans (p.label n).2.symm)
    have f := small _ hn.1
    rw [e] at f
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add f (small _ hn.2)).trans_eq (add_halves ε))
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,φ,mφ,hφ⟩ := (compact.prod compact).tendsto_subseq'
    (x := fun n => (x (i n),x (k n))) inside.frequently
  exact ⟨_,_,a,g,d,old.subseq mφ,mφ.tendsto_atTop.eventually near,
    u,hu,v,hv,hφ.fst_nhds,hφ.snd_nhds⟩

end Tame.Triangle
