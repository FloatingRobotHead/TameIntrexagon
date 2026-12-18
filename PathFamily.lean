module

public import PathFields
public import ConeFamily
public import ConePath

@[expose] public section

/-!
# Uniform tests for displacements varying over a path of levels

Use the same two-ray tolerance for the entire path. Time-independent
displacements and constant levels then recover the single-level tests.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private def movedTime (F : PathField) (ε : ℝ) (i : Bool) (x : Time × FrameBase D.τ) (r : ℝ) :=
  D.moved (slice F x.1) ε i x.2 r

private theorem moved_time_cont (F : PathField) (cf : ∀ i, Continuous (F i)) (ε : ℝ) (i : Bool) :
    Continuous (D.movedTime F ε i).uncurry := by
  have cp := (pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce i).comp
    (show Continuous (fun z : (Time × FrameBase D.τ) × ℝ => (z.1.2,z.2)) from continuous_fst.snd.prodMk continuous_snd)
  have cv : Continuous (fun z : (Time × FrameBase D.τ) × ℝ => ((z.1.1,vertices K D.w z.1.2),z.2)) :=
    (continuous_fst.fst.prodMk ((vertices_continuous K D.w).comp continuous_fst.snd)).prodMk continuous_snd
  have hh := cp.sub (((cf i).comp cv).const_smul ε)
  convert hh using 1
  funext z
  rfl

private theorem moved_time_small (F : PathField) (cf : ∀ i, Continuous (F i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∀ i (x : Time × FrameBase D.τ), ∀ r ∈ Icc 0 (lastStation K),
      dist (D.movedTime F ε i x r) (pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x.2 r) ≤ D.η := by
  let A := ((univ : Set Time) ×ˢ range (vertices K (τ := D.τ) D.w)) ×ˢ Icc 0 (lastStation K)
  have ca : IsCompact A := (isCompact_univ.prod (isCompact_range (vertices_continuous K D.w))).prod isCompact_Icc
  choose R pos bound using fun i => (ca.image (cf i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  have br (i : Bool) : R i ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨D.η / M, div_pos D.he hm, ?_⟩
  intro ε hε i x r hr
  have h : ‖F i ((x.1,vertices K D.w x.2),r)‖ ≤ M :=
    (bound i _ (mem_image_of_mem _ (show ((x.1,vertices K D.w x.2),r) ∈ A from
      ⟨⟨mem_univ _,mem_range_self _⟩,hr⟩))).trans (br i)
  unfold movedTime moved slice
  rw [dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  exact (mul_le_mul_of_nonneg_left h hε.1.le).trans ((lt_div_iff₀ hm).mp hε.2).le

private theorem cross_of_test {η₀ : ℝ} (spare : D.η + 2*D.η ≤ η₀)
    (se : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (L : Time → Bool → ℝ)
    (choose : ∀ R : Bool → Time × FrameBase D.τ → ℝ → Space,
      (∀ i, Continuous (R i).uncurry) →
      (∀ i s d u, R i (s,topEdge d,u) = R i (s,bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.2.1 t) ≤ η₀) →
      ∀ F : Time × FrameBase D.τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ (u : Time) (p : FrameBase D.τ) (a b : Time) (r s : ℝ),
        F (u,p) = 0 ∧ (∀ i, growth K D.hw D.hs p i * D.C i p = L u i) ∧
        (∀ i, gap D.w p i ∈ Ioo D.w (1-D.w)) ∧
        Gaps p.1 a b D.σ ∧ D.σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false (u,p) r = travel K (p.1,a) ∧ R true (u,p) s = travel K (p.1,b) ∧
        D.ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        D.ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s) : D.Crosses L := by
    have baseClose (i) (x : FrameBase D.τ) (r) :
        dist (pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x r) (secant K x.1 r) ≤ 2*D.η := by
      unfold pair secant
      exact close D.he _ _ _ _ _ _ _ _ _ _ _
    intro G cg Q cq neg posQ
    obtain ⟨δ,hd,small⟩ := D.moved_time_small G cg
    refine ⟨δ,hd,?_⟩
    intro e he'
    have bound (i : Bool) (x : Time × FrameBase D.τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
        dist (D.movedTime G e i x r) (secant K x.2.1 r) ≤ η₀ := by
      apply (dist_triangle _ (pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x.2 r) _).trans
      apply (add_le_add (small e he' i x r hr) (baseClose i x.2 r)).trans
      exact spare
    obtain ⟨u,x,a,b,r,s,zero,eq,_,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      choose (D.movedTime G e) (D.moved_time_cont G cg e)
        (fun i v => D.moved_periodic (slice G v) e se i) bound
        (fun x => Q (x.1,vertices K D.w x.2))
        (cq.comp (continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd)))
        (fun _ _ _ => by simp only [vertices_seam]) (fun _ => neg _) (fun _ => posQ _)
    exact ⟨u,(x,a,b,r,s),⟨eq,gaps,apart,hr,hs',red,blue,pr,ps⟩,zero⟩

/-- Constant paths and time-independent fields give the single-level response. -/
private theorem constant_response (level : PairLevel)
    (cross : D.Crosses (fun _ => level)) : (D.atLevel level).Responsive := by
  apply (D.atLevel level).responsive_of_small
  intro F cf
  obtain ⟨δ,hδ,hit⟩ := cross (fun i y => F i (y.1.2,y.2))
    (fun i => (cf i).comp (continuous_fst.snd.prodMk continuous_snd))
    (fun v => v.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
    (fun _ => by norm_num) (fun _ => by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨u,z,hz,_⟩ := hit ε he
  exact ⟨z,hz⟩

end
end Tame.Ray.Box.ConeTest

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box Box.ConeTest
noncomputable section

private theorem ignore_time {K : Knot} {τ ρ σ w lo hi η : ℝ}
    {hw : 0 < w} {hw' : w < 1/2}
    (choose : ∀ R : Bool → Time × FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i s d u, R i (s,topEdge d,u) = R i (s,bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.2.1 t) ≤ η) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo hi) →
      ∀ F : Time × FrameBase τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ (u : Time) (p : FrameBase τ) (a b : Time) (r s : ℝ),
        F (u,p) = 0 ∧ (∀ i, growth K hw hw' p i * C i p = L u i) ∧
        (∀ i, gap w p i ∈ Ioo w (1-w)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false (u,p) r = travel K (p.1,a) ∧ R true (u,p) s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s) :
      ∀ R : Bool → FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ η) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo hi) →
      ∀ F : Time × FrameBase τ → ℝ, Continuous F →
      (∀ s d u, F (s,topEdge d,u) = F (s,bottom d,u)) →
      (∀ x, F (0,x) < 0) → (∀ x, 0 < F (1,x)) →
      ∃ (u : Time) (p : FrameBase τ) (a b : Time) (r s : ℝ),
        F (u,p) = 0 ∧ (∀ i, growth K hw hw' p i * C i p = L u i) ∧
        (∀ i, gap w p i ∈ Ioo w (1-w)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  intro R cr sr br C cc sc bc L cl ll F cf sf neg pos
  exact choose (fun i x => R i x.2)
    (fun i => (cr i).comp (continuous_fst.snd.prodMk continuous_snd))
    (fun i _ => sr i) (fun i x => br i x.2) C cc sc bc L cl ll F cf sf neg pos

set_option maxHeartbeats 320000 in
theorem wide_path_cone_family (K : Knot) (exterior : ManyHits K (Option Bool)) :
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
      (∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo H) →
        ∃ U : Set StageFrame, IsCompact U ∧ IsConnected U ∧
          (∀ u : Time, ∃ y ∈ U, y.1 = u) ∧
          ∀ y ∈ U, ∃ z ∈ RawTest K hw hw' ρ σ c δ p μ κ E C (L y.1), vertices K w z.1 = y.2) ∧
      let D : Box.ConeTest K := ⟨τ,w,ρ,σ,c,δ,p,μ,κ,hw,hw',ht,hc,he,E,ce,C,cc,fun _ => H⟩
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo H) → D.Crosses L := by
  obtain ⟨ρ,τ,σ,η₀,hρ,_,ht,ht',hs,hη₀,select⟩ := wide_path_fields K exterior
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
  let T : ConeTest K := ⟨τ,w,ρ,σ,c,η/2,p,μ,κ,hw,hw',ht,hc,half_pos hη,E,ce,C,cc,fun _ => H⟩
  have cross : ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo H) →
      T.Crosses L := by
    intro L cl levels
    apply T.cross_of_test (η₀ := η₀) _ se L
    · exact fun R cr sr br => choose R cr sr br C cc sc bc L cl levels
    · change η/2 + 2*(η/2) ≤ η₀
      linarith only [spare,hη]
  have through := ignore_time (K := K) (τ := τ) (ρ := ρ) (σ := σ)
    (hw := hw) (hw' := hw') (η := η₀) (lo := lo) (hi := H) choose
    (pair K hw hw' c (η/2) p μ κ E)
    (pair_cont K hw hw' p μ κ E ht hc (η/2) ce)
    (pair_periodic K hw hw' p μ κ E c (η/2) se)
    (fun i y t _ => (pair_close K hw hw' p μ κ E c hη i y t).trans
      (spare.trans (half_lt_self hη₀).le))
    C cc sc bc
  refine ⟨?_,?_,cross⟩
  swap
  ·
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
  · exact T.constant_response level (cross _ continuous_const (fun _ => rangeL))
  · obtain ⟨_,x,a,b,r,s,_,levels,inside,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      through (fun _ => level) continuous_const (fun _ => rangeL)
        (fun x => x.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
        (fun _ _ _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    exact ⟨(x,a,b,r,s),⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩,inside⟩

end
end Tame.Ray.Split
