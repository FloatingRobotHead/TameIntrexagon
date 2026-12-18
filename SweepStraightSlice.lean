module

public import SweepScaleLimits
public import SweepReciprocal

@[expose] public section

/-!
# A slice from two scales on a straight limiting axis

Within a repeated finite label, station coordinates and any additional
compact data can be made as close as specified.  Uniform station margins
survive this exchange of the two indices.  Take the auxiliary station
strictly below both the moving and limiting middle station.
-/
namespace Tame.Ray.Box.ScaleArray
open Filter Topology Set Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {α X : Type*} [Finite α] [PseudoMetricSpace X]

theorem Reciprocal.straight_slice (rate : A.Reciprocal) (m : ℕ) (color : ℕ → α)
    {c C : ℝ} {q r v t : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C)
    (bound : ∀ᶠ n in atTop, c * A.μ m n < r n ∧ r n < q n ∧ q n < C * A.μ m n)
    {δ M : ℝ} (hd : 0 < δ)
    (sta : ∀ᶠ n in atTop, δ ≤ v n ∧ v n + δ ≤ t n ∧ t n ≤ M)
    (x : ℕ → X) {S : Set X} (compact : IsCompact S) (mem : ∀ᶠ n in atTop, x n ∈ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ i k a g d, SpacedPairs color (A.μ m) q r i k a g d ∧
      (∀ᶠ n in atTop, dist (x (i n)) (x (k n)) < ε) ∧
      (∃ u ∈ S, ∃ w ∈ S, Tendsto (x ∘ i) atTop (𝓝 u) ∧ Tendsto (x ∘ k) atTop (𝓝 w)) ∧
      ∃ (V T : ℝ) (y : ℕ → ℝ), 0 < V ∧ V < T ∧
        Tendsto (v ∘ k) atTop (𝓝 V) ∧ Tendsto (t ∘ i) atTop (𝓝 T) ∧
        Tendsto y atTop (𝓝 V) ∧ (∀ n, y n < V) ∧
        ∀ᶠ n in atTop, 0 < y n ∧ y n < v (k n) ∧ 0 < v (k n) ∧ v (k n) < t (i n) ∧
          (q (k n) - r (i n)) * v (k n) ∈
            uIoo 0 ((0 - r (i n) * y n) * (t (i n) - v (k n)) / (t (i n) - y n)) := by
  let F (n : ℕ) := (x n,v n,t n)
  have data : ∀ᶠ n in atTop, F n ∈ S ×ˢ Icc δ M ×ˢ Icc δ M := by
    filter_upwards [sta,mem] with n hs hm
    exact ⟨hm,⟨hs.1,by linarith [hs.2.1,hs.2.2]⟩,by linarith [hs.1,hs.2.1],hs.2.2⟩
  have hp := sq_pos_of_pos (A.sizes m 0).1
  obtain ⟨i,k,a,g,d,p,near,⟨u,b,T⟩,hu,⟨w,V,j⟩,hw,ci,ck⟩ :=
    spaced_near color hc hC hp (fun n => congrFun (rate m) n) bound F
      (compact.prod (isCompact_Icc.prod isCompact_Icc)) data (lt_min he (half_pos hd))
  have close : ∀ᶠ n in atTop,
      dist (x (i n)) (x (k n)) < ε ∧ |v (i n) - v (k n)| < δ/2 := by
    filter_upwards [near] with n hn
    simp only [F,Prod.dist_eq,max_lt_iff,lt_min_iff,Real.dist_eq] at hn
    exact ⟨hn.1.1,hn.2.2.1⟩
  have cv : Tendsto (v ∘ k) atTop (𝓝 V) := ck.snd_nhds.fst_nhds
  have ct : Tendsto (t ∘ i) atTop (𝓝 T) := ci.snd_nhds.snd_nhds
  have vpos : 0 < V := hd.trans_le hw.2.1.1
  have vt : V < T := by
    have gap : V + δ/2 ≤ T := by
      apply le_of_tendsto_of_tendsto (cv.add_const _) ct
      filter_upwards [close,p.first.tendsto_atTop.eventually sta] with n hn hi
      change v (k n) + δ/2 ≤ t (i n)
      linarith only [(abs_lt.mp hn.2).1,hi.2.1]
    exact (lt_add_of_pos_right _ (half_pos hd)).trans_le gap
  obtain ⟨y,cy,small,slice⟩ := p.slice vpos vt cv ct
  exact ⟨i,k,a,g,d,p,close.mono (fun _ h => h.1),
    ⟨u,hu.1,w,hw.1,ci.fst_nhds,ck.fst_nhds⟩,
    V,T,y,vpos,vt,cv,ct,cy,small,slice⟩

end
end Tame.Ray.Box.ScaleArray
