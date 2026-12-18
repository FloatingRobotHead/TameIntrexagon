module

public import SweepSpacing
public import ShapeAdjustedFamily

@[expose] public section

/-!
# Simultaneous spacing and continuous corrections

Choose the common radius below the required separation before
applying either displacement theorem. The adjusted fields and the
ordinary station fields use the same schedule and gap bounds.
-/
namespace Tame.Ray.Split
open Set Box Model Lift
noncomputable section

/-- Constant paths and time-independent fields give the single-level response. -/
private theorem strong_constant_response {K : Knot} (D : ConeTest K) (f : Schedule D.τ) (level : PairLevel)
    (cross : D.Moves f (fun _ => level)) : (D.vary f level).Responsive := by
  apply (D.vary f level).responsive_of_small
  intro F cf
  obtain ⟨δ,hδ,hit⟩ := cross (fun i y => F i (y.1.2,y.2))
    (fun i => (cf i).comp (continuous_fst.snd.prodMk continuous_snd))
    (fun v => v.1.val - 1/2) (continuous_fst.subtype_val.sub continuous_const)
    (fun _ => by norm_num) (fun _ => by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨u,z,hz,_⟩ := hit ε he
  exact ⟨z,hz⟩


set_option maxHeartbeats 500000 in
theorem wide_adjusted_cross_family (K : Knot) (exterior : ManyHits K (Option Bool)) :
    ∃ (τ σ c ρ δ a H : ℝ) (tol : Shape → ℝ) (ht : 0 < τ) (hc : 0 < c) (he : 0 < δ),
      τ < 1/4 ∧ 0 < σ ∧ 0 < a ∧ 0 < H ∧ H < 3/4 ∧ 0 < ρ ∧
      CrossSpacing K ρ τ σ δ ∧ 2*δ < σ/8 ∧
      (∀ q : Shape, q.Safe a → 0 < tol q) ∧
      ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hs : w < 1/2),
      w ≤ lo ∧ Captures K τ lo H w ∧
      ∀ (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i)),
        (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
        (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) →
      (∀ q : Shape, q.Safe a →
        ∀ (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry),
          (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
          Budget K E (tol q) → ∀ l ∈ levelsIn lo H,
          let D : ConeTest K := ⟨τ,w,ρ,σ,c,δ,q.p,q.μ,q.κ,hw,hs,ht,hc,he,E,ce,C,cc,l⟩
          D.Responsive ∧ ∀ z ∈ D.S, D.strict z ∧ D.Real z ∧ AheadHits K z.1 z.2.1 z.2.2.1) ∧
      let D : ConeTest K := ⟨τ,w,ρ,σ,c,δ,0,0,0,hw,hs,ht,hc,he,0,fun _ => continuous_const,C,cc,fun _ => H⟩
      ∀ (f : Schedule τ) (L : Time → PairLevel),
        Continuous L → (∀ u i, L u i ∈ Icc lo H) → D.Moves f L ∧ D.AdjustedMoves f L := by
  obtain ⟨ρ,τ,σ₀,η₀,hρ,_,ht,ht',hs₀,hη₀,select⟩ := wide_path_fields K exterior
  obtain ⟨d,hd,cross⟩ := cross_spacing K hρ ht
  let σ := min σ₀ d
  have hs : 0 < σ := lt_min hs₀ hd
  have old : σ ≤ σ₀ := min_le_left _ _
  have sd : σ ≤ d := min_le_right _ _
  let η := min (min (η₀/2) (ρ/2)) (σ/16)
  have hη : 0 < η := lt_min (lt_min (half_pos hη₀) (half_pos hρ)) (by positivity)
  have spare : η ≤ η₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have smallη : η < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have thin : 2*(η/2) < σ/8 := by linarith only [hs,show η ≤ σ/16 from min_le_right _ _]
  have gap := cross σ (η/2) hs sd (by linarith only [thin,hs,sd])
  obtain ⟨c,hc,uniform⟩ := uniform_strict_split K ht hρ hs
  obtain ⟨ε,he,near⟩ := uniform (η/2) (half_pos hη)
  obtain ⟨a,ha,ae,tol,cert⟩ := certified_shapes K ht hρ hc he
  let H := min (1/2 : ℝ) (ε/2)
  have pos : 0 < H := lt_min (by norm_num) (half_pos he)
  have small : H < 3/4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ,σ,c,ρ,η/2,a,H,tol,ht,hc,half_pos hη,ht',hs,ha,pos,small,hρ,gap,thin,fun q h => (cert q h).1,?_⟩
  intro lo hlo _
  obtain ⟨w,hw,hw',trim,capture,choose⟩ := select lo H hlo small
  refine ⟨w,hw,hw',trim,capture,?_⟩
  intro C cc sc bc
  let T : ConeTest K :=
    ⟨τ,w,ρ,σ,c,η/2,0,0,0,hw,hw',ht,hc,half_pos hη,0,fun _ => continuous_const,C,cc,fun _ => H⟩
  have moves : ∀ (f : Schedule τ) (L : Time → PairLevel),
      Continuous L → (∀ u i, L u i ∈ Icc lo H) → T.Moves f L ∧ T.AdjustedMoves f L := by
    intro f L cl levels
    constructor
    · apply T.moves_of_test (η₀ := η₀) _ f L cl
      · intro R cr sr br F cf sf neg posF
        obtain ⟨u,x,a,b,r,s,z,v,f,g,t,rest⟩ :=
          choose R cr sr br C cc sc bc L cl levels F cf sf neg posF
        exact ⟨u,x,a,b,r,s,z,v,f,⟨old.trans g.1,old.trans g.2.1,
          old.trans g.2.2.1,old.trans g.2.2.2⟩,old.trans t,rest⟩
      · change η/2 + 2*(η/2) ≤ η₀
        linarith only [spare,hη]
    apply T.adjusted_moves_of_test (η₀ := η₀) _ f L cl
    · intro R cr sr br F cf sf neg posF
      obtain ⟨u,x,a,b,r,s,z,v,f,g,t,rest⟩ :=
        choose R cr sr br C cc sc bc L cl levels F cf sf neg posF
      exact ⟨u,x,a,b,r,s,z,v,f,⟨old.trans g.1,old.trans g.2.1,
        old.trans g.2.2.1,old.trans g.2.2.2⟩,old.trans t,rest⟩
    · change η/2 + 2*(η/2) ≤ η₀
      linarith only [spare,hη]
  refine ⟨?_,moves⟩
  intro q safe E ce se be level rangeL
  let schedule : Schedule τ := ⟨fun _ => q,fun _ => E,continuous_const,continuous_const,
    continuous_const,fun i => (ce i).comp continuous_snd,fun _ => se⟩
  refine ⟨strong_constant_response T schedule level
    (moves schedule (fun _ => level) continuous_const (fun _ => rangeL)).1,?_⟩
  obtain ⟨_,le,certificate⟩ := cert q safe
  obtain ⟨hp,_,hm,mp,_⟩ := safe
  have pp : |q.p| < ε := by rw [abs_of_pos hp.1]; exact hp.2.trans_le ae
  have pm : |q.μ| < ε := by rw [abs_of_pos hm]; linarith only [hm,mp,hp.2,ae]
  rintro ⟨x,a,b,r,s⟩ ⟨levels,gaps,apart,hr,hs',red,blue,pr,ps⟩
  have bounds (i : Bool) : |growth K hw hw' x i| < ε :=
    small_increase (levels i) (bc i x) (hlo.trans_le (rangeL i).1)
      ((rangeL i).2.trans (min_le_right _ _))
  have ne := be false x r hr
  have nf := be true x s hs'
  let h := offset hw hw' x false
  let j := offset hw hw' x true
  obtain ⟨ha,jb,cr,cb,red',blue',sep,strictR,strictB⟩ :=
    near x.1 a b h j (wz K hw hw' x) q.κ r s q.p q.μ (E false x r) (E true x s)
      (anchor_wz K hw hw' x) gaps apart hr hs' pr ps (bounds false) (bounds true)
      pp pm
      (ne.trans_le le) (nf.trans_le le) red blue
  have redNear := pair_close K hw hw' q.p q.μ q.κ E c hη false x r
  have blueNear := pair_close K hw hw' q.p q.μ q.κ E c hη true x s
  rw [red] at redNear
  rw [blue] at blueNear
  have forwardPair : AheadHits K x a b :=
    ⟨ahead_of_counted K ht smallη hr.1 pr redNear,
      ahead_of_counted K ht smallη hs'.1 ps blueNear⟩
  refine ⟨⟨strictR,strictB⟩,⟨gaps,apart,hr,hs',cr,cb,?_⟩,forwardPair⟩
  exact fit_of_samples (h := h) (j := j) (κ := q.κ) hs gaps
    (offset_pos hw hw' x false) (offset_pos hw hw' x true) ha jb sep red' blue'
    (certificate x.1 h r s hr hs' pr ps _ _ ne nf)

end
end Tame.Ray.Split
