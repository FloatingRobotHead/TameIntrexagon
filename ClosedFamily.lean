module

public import ClosedTests

@[expose] public section

/-! Keep the original closed hit tests, rather than imposing strict
conditions on a compact set. Every point of the test set is then
shown to meet the strict conditions by the same uniform estimates. -/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

set_option maxHeartbeats 1200000 in
theorem closed_family_forward (K : Knot) (exterior : SignedTests K) :
    ∃ (τ σ c p μ ρ δ : ℝ) (κ : Time) (ν H : ℝ),
      0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧
      κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hw' : w < 1/2),
      ∀ E : Errors τ, (∀ i, Continuous (E i).uncurry) →
        (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
        (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
        (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
        (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo H) →
      let S := RawTest K hw hw' ρ σ c δ p μ κ E C level
      IsCompact S ∧ (∃ z ∈ S, ∀ i, gap w z.1 i ∈ Ioo w (1-w)) ∧
      ∀ z ∈ S, Realized K hw hw' σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
         AheadHits K z.1 z.2.1 z.2.2.1 := by
  obtain ⟨ρ,τ,σ,η₀,hρ,_,ht,ht',hs,hη₀,select⟩ := twoRays K exterior
  let η := min η₀ (ρ/2)
  have hη : 0 < η := lt_min hη₀ (half_pos hρ)
  have smallη : η < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨c,hc,uniform⟩ := uniform_separated_split K ht hρ hs
  obtain ⟨ε,he,near⟩ := uniform (η/2) (half_pos hη)
  obtain ⟨p,μ,κ,ζ,hp,hm,hk,hζ,certificate⟩ := small_model K ht hρ hc he
  let H := min (1/2 : ℝ) (ε/2)
  have pos : 0 < H := lt_min (by norm_num) (half_pos he)
  have small : H < 3/4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ,σ,c,p,μ,ρ,η/2,κ,min ε ζ,H,ht,ht',hs,hc,hp.1,hm.1,hk,lt_min he hζ,pos,hρ,half_pos hη,?_⟩
  intro lo hlo _
  obtain ⟨w,hw,hw',choose⟩ := select lo H hlo small
  refine ⟨w,hw,hw',?_⟩
  intro E ce se be C cc sc bc level rangeL
  refine ⟨raw_compact K ht hw hw' ρ σ hc (η/2) p μ κ E ce C cc level,?_,?_⟩
  · obtain ⟨x,a,b,r,s,levels,inside,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      choose (pair K hw hw' c (η/2) p μ κ E) (pair_cont K hw hw' p μ κ E ht hc (η/2) ce)
        (pair_periodic K hw hw' p μ κ E c (η/2) se)
        (fun i y t _ => (pair_close K hw hw' p μ κ E c hη i y t).trans (min_le_left _ _))
        C cc sc bc level rangeL
    exact ⟨(x,a,b,r,s),⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩,inside⟩
  rintro ⟨x,a,b,r,s⟩ ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
  have bounds (i : Bool) : |growth K hw hw' x i| < ε :=
    small_increase (levels i) (bc i x) (hlo.trans_le (rangeL i).1)
      ((rangeL i).2.trans (min_le_right _ _))
  have ne := lt_min_iff.mp (be false x r hr)
  have nf := lt_min_iff.mp (be true x s hs')
  let h := offset hw hw' x false
  let j := offset hw hw' x true
  obtain ⟨ha,jb,cr,cb,red',blue',sep⟩ :=
    near x.1 a b h j (wz K hw hw' x) κ r s p μ (E false x r) (E true x s)
      (anchor_wz K hw hw' x) gaps apart hr hs' pr ps (bounds false) (bounds true)
      (by rw [abs_of_pos hp.1]; exact hp.2) (by rw [abs_of_pos hm.1]; exact hm.2)
      ne.1 nf.1 red blue
  have redNear := pair_close K hw hw' p μ κ E c hη false x r
  have blueNear := pair_close K hw hw' p μ κ E c hη true x s
  rw [red] at redNear
  rw [blue] at blueNear
  have forwardPair : AheadHits K x a b :=
    ⟨ahead_of_counted K ht smallη hr.1 pr redNear,
      ahead_of_counted K ht smallη hs'.1 ps blueNear⟩
  refine ⟨⟨gaps,apart,hr,hs',cr,cb,?_⟩,forwardPair⟩
  exact fit_of_samples (h := h) (j := j) (κ := κ) hs gaps
    (offset_pos hw hw' x false) (offset_pos hw hw' x true) ha jb sep red' blue'
    (certificate x.1 h r s hr hs' pr ps _ _ ne.2 nf.2)

end
end Tame.Ray.Split
