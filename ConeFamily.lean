module

public import ConeResponse

@[expose] public section

/-!
# Uniform tests that admit small displacements of both rays

Leave room inside the original two-ray tolerance for arbitrary continuous
fields on the physical frames and the two stations.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

set_option maxHeartbeats 1200000 in
theorem wide_cone_family_forward (K : Knot) (exterior : ManyHits K (Option Bool)) :
    ∃ (τ σ c p μ ρ δ : ℝ) (κ : Time) (ν H : ℝ),
      ∃ (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ),
      τ < 1/4 ∧ 0 < σ ∧ 0 < p ∧ 0 < μ ∧
      κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧ H < 3/4 ∧ 0 < ρ ∧
      ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hw' : w < 1/2),
      w ≤ lo ∧ Captures K τ lo H w ∧
      ∀ (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry),
        (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
        (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) →
      ∀ (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i)),
        (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
        (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) →
      (∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo H) →
      let S := RawTest K hw hw' ρ σ c δ p μ κ E C level
      let D : Box.ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hw',ht,hc,he,E,ce,C,cc,level⟩
      IsCompact S ∧ D.Responsive ∧ (∀ z ∈ S, D.strict z) ∧
      (∃ z ∈ S, ∀ i, gap w z.1 i ∈ Ioo w (1-w)) ∧
      ∀ z ∈ S, Realized K hw hw' σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
         AheadHits K z.1 z.2.1 z.2.2.1) ∧
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo H) →
        ∃ U : Set StageFrame, IsCompact U ∧ IsConnected U ∧
          (∀ u : Time, ∃ y ∈ U, y.1 = u) ∧
          ∀ y ∈ U, ∃ z ∈ RawTest K hw hw' ρ σ c δ p μ κ E C (L y.1), vertices K w z.1 = y.2 := by
  obtain ⟨ρ,τ,σ,η₀,hρ,_,ht,ht',hs,hη₀,select⟩ := wide_path_rays K exterior
  let η := min (η₀/2) (ρ/2)
  have hη : 0 < η := lt_min (half_pos hη₀) (half_pos hρ)
  have spare : η ≤ η₀ / 2 := min_le_left _ _
  have smallη : η < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨c,hc,uniform⟩ := uniform_strict_split K ht hρ hs
  obtain ⟨ε,he,near⟩ := uniform (η/2) (half_pos hη)
  obtain ⟨p,μ,κ,ζ,hp,hm,hk,hζ,certificate⟩ := small_model K ht hρ hc he
  let H := min (1/2 : ℝ) (ε/2)
  have pos : 0 < H := lt_min (by norm_num) (half_pos he)
  have small : H < 3/4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ,σ,c,p,μ,ρ,η/2,κ,min ε ζ,H,ht,hc,half_pos hη,ht',hs,hp.1,hm.1,hk,lt_min he hζ,pos,small,hρ,?_⟩
  intro lo hlo _
  obtain ⟨w,hw,hw',trim,capture,choose⟩ := select lo H hlo small
  refine ⟨w,hw,hw',trim,capture,?_⟩
  intro E ce se be C cc sc bc
  have through := choose (pair K hw hw' c (η/2) p μ κ E)
    (pair_cont K hw hw' p μ κ E ht hc (η/2) ce)
    (pair_periodic K hw hw' p μ κ E c (η/2) se)
    (fun i y t _ => (pair_close K hw hw' p μ κ E c hη i y t).trans
      (spare.trans (half_lt_self hη₀).le))
    C cc sc bc
  constructor
  case right =>
    intro L cl levels
    apply test_continuum K ht hw hw' ρ σ hc (η/2) p μ κ E ce C cc L cl
    intro F cf sf neg pop
    obtain ⟨u,x,a,b,r,s,zero,eq,_,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      through L cl levels F cf sf neg pop
    exact ⟨u,(x,a,b,r,s),⟨eq,gaps,apart,hr,hs',red,blue,pr,ps⟩,zero⟩
  intro level rangeL
  let D : Box.ConeTest K := ⟨τ,w,ρ,σ,c,η/2,p,μ,κ,hw,hw',ht,hc,half_pos hη,E,ce,C,cc,level⟩
  have exactAt : ∀ z ∈ RawTest K hw hw' ρ σ c (η/2) p μ κ E C level, D.strict z ∧
      Realized K hw hw' σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
      AheadHits K z.1 z.2.1 z.2.2.1 := by
    rintro ⟨x,a,b,r,s⟩ ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
    have bounds (i : Bool) : |growth K hw hw' x i| < ε :=
      small_increase (levels i) (bc i x) (hlo.trans_le (rangeL i).1)
        ((rangeL i).2.trans (min_le_right _ _))
    have ne := lt_min_iff.mp (be false x r hr)
    have nf := lt_min_iff.mp (be true x s hs')
    let h := offset hw hw' x false
    let j := offset hw hw' x true
    obtain ⟨ha,jb,cr,cb,red',blue',sep,strictR,strictB⟩ :=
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
    refine ⟨⟨strictR,strictB⟩,⟨gaps,apart,hr,hs',cr,cb,?_⟩,forwardPair⟩
    exact fit_of_samples (h := h) (j := j) (κ := κ) hs gaps
      (offset_pos hw hw' x false) (offset_pos hw hw' x true) ha jb sep red' blue'
      (certificate x.1 h r s hr hs' pr ps _ _ ne.2 nf.2)
  refine ⟨D.compact,?_,fun z hz => (exactAt z hz).1,?_,fun z hz => (exactAt z hz).2⟩
  · apply D.responsive_of_small
    intro F cf
    obtain ⟨δ,hd,close⟩ := D.moved_small F cf
    refine ⟨δ,hd,?_⟩
    intro t ht'
    have bound (i : Bool) (x : FrameBase τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
        dist (D.moved F t i x r) (secant K x.1 r) ≤ η₀ := by
      apply (dist_triangle _ (pair K hw hw' c (η/2) p μ κ E i x r) _).trans
      apply (add_le_add (close t ht' i x r hr) (pair_close K hw hw' p μ κ E c hη i x r)).trans
      change η / 2 + η ≤ η₀
      linarith
    obtain ⟨_,x,a,b,r,s,_,levels,_,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      choose (D.moved F t) (D.moved_cont F cf t) (D.moved_periodic F t se) bound C cc sc bc
        (fun _ => level) continuous_const (fun _ => rangeL)
        (fun x => x.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
        (fun _ _ _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    exact ⟨(x,a,b,r,s),levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
  · obtain ⟨_,x,a,b,r,s,_,levels,inside,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      through (fun _ => level) continuous_const (fun _ => rangeL)
        (fun x => x.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
        (fun _ _ _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    exact ⟨(x,a,b,r,s),⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩,inside⟩

end
end Tame.Ray.Split
