module

public import Reach

@[expose] public section

/-! The same choice of width gives opposite face signs for the path argument
and bounds all physical gaps for solutions at any other width. -/
namespace Tame.Ray.Box
open Set
noncomputable section

/-- Any admissible weighted increase in the level interval forces the
physical gap into the box of width parameter w. -/
def Captures (K : Knot) (τ lo hi w : ℝ) : Prop :=
  ∀ {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool) (c : ℝ),
    c ∈ Icc (3/4 : ℝ) (5/4) → growth K hv hv' x i * c ∈ Icc lo hi → gap v x i ∈ Icc w (1-w)

set_option maxHeartbeats 800000 in
theorem wide_path_rays (K : Knot) (h : ManyHits K (Option Bool)) :
    ∃ ρ τ σ η : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < η ∧
      ∀ lo hi : ℝ, 0 < lo → hi < 3/4 →
      ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      δ ≤ lo ∧ Captures K τ lo hi δ ∧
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
        F (u,p) = 0 ∧ (∀ i, growth K hd hs p i * C i p = L u i) ∧
        (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  obtain ⟨ρ,hp,hρ,τ,σ,ht,hτ,hσ,all⟩ := h
  obtain ⟨η,hη,combine⟩ := glue K ht hσ
  refine ⟨ρ,τ,σ,η,hp,hρ,ht,hτ,hσ,hη,?_⟩
  intro lo hi pos small
  obtain ⟨d,hd0,hs0,sign⟩ := gap_faces K pos small
  let δ := min d lo
  have hd : 0 < δ := lt_min hd0 pos
  have hs : δ < 1/2 := (min_le_left _ _).trans_lt hs0
  have hd' : δ ≤ d := min_le_left _ _
  have boundsAt {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool)
      (c : ℝ) (hc : c ∈ Icc (3/4 : ℝ) (5/4)) :
      (gap v x i ≤ δ → growth K hv hv' x i * c < lo) ∧
      (1-δ ≤ gap v x i → hi < growth K hv hv' x i * c) := by
    have h := gap_mem hv' x i
    have b := sign (wz K hv hv' x) _ (start_mem ht x i) (gap v x i)
      ⟨hv.le.trans h.1,h.2.trans (sub_le_self _ hv.le)⟩ c hc
    exact ⟨fun h => b.1 (h.trans hd'),fun h => b.2 ((sub_le_sub_left hd' _).trans h)⟩
  refine ⟨δ,hd,hs,min_le_right _ _,?_,?_⟩
  · intro v hv hv' x i c hc level
    have u := boundsAt hv hv' x i c hc
    exact ⟨(lt_of_not_ge (fun h => (u.1 h).not_ge level.1)).le,
      (lt_of_not_ge (fun h => (u.2 h).not_ge level.2)).le⟩
  have signs (p : FrameBase τ) (i : Bool) (c : ℝ) (hc : c ∈ Icc (3/4 : ℝ) (5/4)) :
      (p.2 i = 0 → growth K hd hs p i * c < lo) ∧
      (p.2 i = 1 → hi < growth K hd hs p i * c) := by
    have u := boundsAt hd hs p i c hc
    exact ⟨fun e => u.1 (by simp [gap,e]),fun e => u.2 (by simp [gap,e]; linarith)⟩
  intro R cR eR near C cC eC bounds L cL hl F cF eF negF posF
  have cp : Continuous (dropTime (τ := τ)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (some i)).comp continuous_snd)
  have ct : Continuous (pathTime (τ := τ)) := (continuous_apply none).comp continuous_snd
  let G : Option Bool → PathCube τ → ℝ
    | none => fun z => F (pathTime z,dropTime z)
    | some i => fun z => growth K hd hs (dropTime z) i * C i (dropTime z) - L (pathTime z) i
  have cg (i) : Continuous (G i) := by
    cases i with
    | none => exact cF.comp (ct.prodMk cp)
    | some i =>
      exact (((growth_continuous K hd hs i).mul (cC i)).comp cp).sub
        ((continuous_apply i).comp (cL.comp ct))
  have eg (i d u) : G i (topEdge d,u) = G i (bottom d,u) := by
    cases i with
    | none => exact eF (u none) d (fun j => u (some j))
    | some i => simp only [G,dropTime,pathTime,growth_seam,eC]
  have neg (i : Option Bool) (z : PathCube τ) (e : z.2 i = 0) : G i z < 0 := by
    cases i with
    | none =>
      change F (z.2 none,dropTime z) < 0
      rw [e]
      exact negF _
    | some i =>
      exact sub_neg.mpr (((signs (dropTime z) i _ (bounds i _)).1 e).trans_le (hl _ i).1)
  have upper (i : Option Bool) (z : PathCube τ) (e : z.2 i = 1) : 0 < G i z := by
    cases i with
    | none =>
      change 0 < F (z.2 none,dropTime z)
      rw [e]
      exact posF _
    | some i =>
      exact sub_pos.mpr ((hl (pathTime z) i).2.trans_lt
        ((signs (dropTime z) i _ (bounds i _)).2 e))
  obtain ⟨S,cS,eS,nS,pick⟩ := combine R cR eR near
  let T (z : PathCube τ) := S (dropTime z)
  have cT : Continuous T.uncurry := cS.comp ((cp.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨z,a,b,r,s,zeros,hg,rs,hr,hs',ha,hb,rest⟩ := all T cT
    (fun d u => eS d (fun i => u (some i))) (fun z => nS (dropTime z)) G cg eg neg upper
  obtain ⟨fa,fb⟩ := pick (dropTime z) a b r s hg hr hs' ha hb
  refine ⟨pathTime z,dropTime z,a,b,r,s,zeros none,fun i => sub_eq_zero.mp (zeros (some i)),
    ?_,hg,rs,hr,hs',fa,fb,rest⟩
  intro i
  have a0 : 0 < (z.2 (some i)).val := (z.2 (some i)).property.1.lt_of_ne (fun e =>
    (neg (some i) z (Subtype.ext e.symm)).ne (zeros (some i)))
  have a1 : (z.2 (some i)).val < 1 := (z.2 (some i)).property.2.lt_of_ne (fun e =>
    (upper (some i) z (Subtype.ext e)).ne (zeros (some i)).symm)
  have w : 0 < 1-2*δ := by linarith
  exact ⟨lt_add_of_pos_right _ (mul_pos w a0),
    by unfold gap dropTime; dsimp; linarith [mul_lt_mul_of_pos_left a1 w]⟩

end
end Tame.Ray.Box

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

set_option maxHeartbeats 1200000 in
theorem wide_path_family_forward (K : Knot) (exterior : ManyHits K (Option Bool)) :
    ∃ (τ σ c p μ ρ δ : ℝ) (κ : Time) (ν H : ℝ),
      0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧
      κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧ H < 3/4 ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hw' : w < 1/2),
      w ≤ lo ∧ Captures K τ lo H w ∧
      ∀ E : Errors τ, (∀ i, Continuous (E i).uncurry) →
        (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
        (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
        (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
        (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) →
      (∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo H) →
      let S := RawTest K hw hw' ρ σ c δ p μ κ E C level
      IsCompact S ∧ (∃ z ∈ S, ∀ i, gap w z.1 i ∈ Ioo w (1-w)) ∧
      ∀ z ∈ S, Realized K hw hw' σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
         AheadHits K z.1 z.2.1 z.2.2.1) ∧
      ∀ L : Time → Bool → ℝ, Continuous L → (∀ u i, L u i ∈ Icc lo H) →
        ∃ U : Set StageFrame, IsCompact U ∧ IsConnected U ∧
          (∀ u : Time, ∃ y ∈ U, y.1 = u) ∧
          ∀ y ∈ U, ∃ z ∈ RawTest K hw hw' ρ σ c δ p μ κ E C (L y.1), vertices K w z.1 = y.2 := by
  obtain ⟨ρ,τ,σ,η₀,hρ,_,ht,ht',hs,hη₀,select⟩ := wide_path_rays K exterior
  let η := min η₀ (ρ/2)
  have hη : 0 < η := lt_min hη₀ (half_pos hρ)
  have smallη : η < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨c,hc,uniform⟩ := uniform_separated_split K ht hρ hs
  obtain ⟨ε,he,near⟩ := uniform (η/2) (half_pos hη)
  obtain ⟨p,μ,κ,ζ,hp,hm,hk,hζ,certificate⟩ := small_model K ht hρ hc he
  let H := min (1/2 : ℝ) (ε/2)
  have pos : 0 < H := lt_min (by norm_num) (half_pos he)
  have small : H < 3/4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ,σ,c,p,μ,ρ,η/2,κ,min ε ζ,H,ht,ht',hs,hc,hp.1,hm.1,hk,lt_min he hζ,pos,small,hρ,half_pos hη,?_⟩
  intro lo hlo _
  obtain ⟨w,hw,hw',trim,capture,choose⟩ := select lo H hlo small
  refine ⟨w,hw,hw',trim,capture,?_⟩
  intro E ce se be C cc sc bc
  have through := choose (pair K hw hw' c (η/2) p μ κ E)
    (pair_cont K hw hw' p μ κ E ht hc (η/2) ce)
    (pair_periodic K hw hw' p μ κ E c (η/2) se)
    (fun i y t _ => (pair_close K hw hw' p μ κ E c hη i y t).trans (min_le_left _ _))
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
  refine ⟨raw_compact K ht hw hw' ρ σ hc (η/2) p μ κ E ce C cc level,?_,?_⟩
  · obtain ⟨_,x,a,b,r,s,_,levels,inside,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
      through (fun _ => level) continuous_const (fun _ => rangeL)
        (fun x => x.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
        (fun _ _ _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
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
