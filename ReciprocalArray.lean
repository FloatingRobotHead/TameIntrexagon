module

public import Seamed
public import CompactScalePairs

@[expose] public section

/-!
# Retaining the middle scale in the periodic construction

The array exists with an exact reciprocal formula for every row. This
is a choice of shape parameters at construction time. Convergence of
the middle parameter to zero alone would give no bounded comparison
between adjacent scales.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

private theorem triple_shapes_ratio {a : ℝ} (ha : 0 < a) :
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

def Reciprocal (A : ScaleArray K L) : Prop :=
  ∀ m, A.μ m = rate ((A.p m)^2)

theorem seamed_reciprocal (h : ManyHits K (Option Bool)) (no : ¬ HasTrefoilHexagon K)
    {L : Set (Set Space)} (cl : L.Countable) :
    ∃ A : ScaleArray K L, A.Seamed ∧ A.Reciprocal := by
  obtain ⟨H,a,pos,small,ha,go⟩ := cone_series_with_seam h no (no_openPairs_continuous no)
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms,ratios⟩ := triple_shapes_ratio ha
  obtain ⟨R,c,periodic,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos) (array_tiny pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1) L cl
  obtain ⟨P,I,J,b,pin⟩ := c.toSeries.pinned no (array_tiny pos)
  refine ⟨⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,?_,?_,p0,μ0,fun m n _ he => c.short_front m n he,
    pin.trim c pos,pin.signs c.toSeries⟩,fun m n k => periodic (cell m n k),ratios⟩
  · intro m n k
    obtain ⟨hp,hm,hk⟩ := model (cell m n k)
    obtain ⟨ep,em,ek⟩ := params m n k
    exact ⟨hp.trans ep,hm.trans em,(congrArg Subtype.val hk).trans ek⟩
  intro m n
  obtain ⟨hp,hm,hk⟩ := params m n 0
  have ok := safe (cell m n 0)
  unfold Shape.Safe at ok
  rw [hp,hm,hk] at ok
  exact ⟨ok.1.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1.1,ks m n,ms m n⟩

theorem Reciprocal.pairs {A : ScaleArray K L} (h : A.Reciprocal) (m : ℕ)
    {α : Type*} [Finite α] (color : ℕ → α) {c C : ℝ} {q r : ℕ → ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (bound : ∀ᶠ n in atTop, c * A.μ m n < r n ∧ r n < q n ∧ q n < C * A.μ m n) :
    ∃ (i k : ℕ → ℕ) (a : α) (d : ℝ), StrictMono i ∧ StrictMono k ∧ 0 < d ∧
      ∀ n, i n < k n ∧ color (i n) = a ∧ color (k n) = a ∧
        0 < r (i n) ∧ d < q (k n) / r (i n) ∧ q (k n) / r (i n) < 1 := by
  rw [h m] at bound
  exact Triangle.reciprocal_scale_pairs color hc hC (sq_pos_of_pos (A.sizes m 0).1) bound

/-- Choose a cluster point of a row before fixing local coordinates.
The selected pairs and both limits are in the chosen neighborhood. -/
theorem Reciprocal.compact_pairs {A : ScaleArray K L} (h : A.Reciprocal) (m : ℕ)
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [FirstCountableTopology X]
    {s : Set X} {u : ℕ → X} (hs : IsCompact s) (hu : ∀ᶠ n in atTop, u n ∈ s) :
    ∃ x ∈ s, MapClusterPt x atTop u ∧
      ∀ V ∈ 𝓝 x, ∀ {c C : ℝ} {q r : ℕ → ℝ}, 0 < c → 0 < C →
      (∀ᶠ n in atTop, u n ∈ V → c * A.μ m n < r n ∧ r n < q n ∧ q n < C * A.μ m n) →
      ∃ (i k : ℕ → ℕ) (a b : X) (d : ℝ), StrictMono i ∧ StrictMono k ∧ 0 < d ∧
        a ∈ s ∩ V ∧ b ∈ s ∩ V ∧ Tendsto (u ∘ i) atTop (𝓝 a) ∧ Tendsto (u ∘ k) atTop (𝓝 b) ∧
        ∀ n, i n < k n ∧ u (i n) ∈ V ∧ u (k n) ∈ V ∧
          0 < r (i n) ∧ d < q (k n) / r (i n) ∧ q (k n) / r (i n) < 1 := by
  obtain ⟨x,hx,cluster,go⟩ := Triangle.compact_scale_pairs hs hu
  refine ⟨x,hx,cluster,?_⟩
  intro V hV c C q r hc hC bound
  rw [h m] at bound
  exact go V hV hc hC (sq_pos_of_pos (A.sizes m 0).1) bound

end ScaleArray
end
end Tame.Ray.Box
