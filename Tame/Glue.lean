module

public import RayBridge
public import Tame.BoxGaps
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Independent rays for the two colors

In the separating graphs the first coordinate is the *point* on the knot.
This makes the selector agree across the seam. The other coordinates are
the base gap and a spatial point. The positive margin between the two
graphs allows the selector to be sampled on the unmodified ray. Thus its
choice at a counted hit is exact even though that hit is on a modified ray.
-/

namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ σ : ℝ}

private theorem shift_eq {x y : ℝ} (h : K.curve x = K.curve y) (c : ℝ) :
    K.curve (x+c) = K.curve (y+c) := by
  have eq : Int.fract x = Int.fract y :=
    K.embedded ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      ((knot_fract K x).trans (h.trans (knot_fract K y).symm))
  have aux (u : ℝ) : K.curve (Int.fract u + c) = K.curve (u+c) := by
    rw [Int.fract, sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u+c) ⌊u⌋
  rw [← aux x,← aux y,eq]

private def key (z : Base τ) (x : Space) := (first K z,z.2.val,x)

private theorem selector (hs : 0 < σ) :
    ∃ (η : ℝ) (F : Space × ℝ × Space → ℝ), 0 < η ∧ η ≤ σ ∧ Continuous F ∧
      (∀ y, F y ∈ Icc (0 : ℝ) 1) ∧
      ∀ (z : Base τ) (a b : Time), Gaps z a b σ →
      ∀ x : Space, (dist x (travel K (z,a)) ≤ η → F (key K z x) = 0) ∧
        (dist x (travel K (z,b)) ≤ η → F (key K z x) = 1) := by
  let D := {p : Base τ × Time × Time | Gaps p.1 p.2.1 p.2.2 σ}
  have cD : IsCompact D := by
    have a : Continuous (fun p : Base τ × Time × Time => p.2.1.val) :=
      continuous_snd.fst.subtype_val
    have b : Continuous (fun p : Base τ × Time × Time => p.2.2.val) :=
      continuous_snd.snd.subtype_val
    have d : Continuous (fun p : Base τ × Time × Time => p.1.2.val) :=
      continuous_fst.snd.subtype_val
    exact ((isClosed_le continuous_const a).inter
      ((isClosed_le continuous_const (d.sub a)).inter
        ((isClosed_le continuous_const (b.sub d)).inter
          (isClosed_le continuous_const (continuous_const.sub b))))).isCompact
  let g (p : Base τ × Time × Time) := key K p.1 (travel K (p.1,p.2.1))
  let h (p : Base τ × Time × Time) := key K p.1 (travel K (p.1,p.2.2))
  have cg : Continuous g :=
    (K.continuous.comp continuous_fst.fst.subtype_val).prodMk
      (continuous_fst.snd.subtype_val.prodMk
        ((travel_continuous K).comp (continuous_fst.prodMk continuous_snd.fst)))
  have ch : Continuous h :=
    (K.continuous.comp continuous_fst.fst.subtype_val).prodMk
      (continuous_fst.snd.subtype_val.prodMk
        ((travel_continuous K).comp (continuous_fst.prodMk continuous_snd.snd)))
  have dis : Disjoint (g '' D) (h '' D) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨z,a,b⟩,⟨ha,haz,_,_⟩,rfl⟩ ⟨⟨w,c,d⟩,⟨_,_,hdw,hd⟩,e⟩
    change (first K w,w.2.val,travel K (w,d)) = (first K z,z.2.val,travel K (z,a)) at e
    obtain ⟨eq,ee⟩ := Prod.mk.inj e
    obtain ⟨eg,et⟩ := Prod.mk.inj ee
    change σ ≤ a.val at ha
    change σ ≤ z.2.val - a.val at haz
    change σ ≤ d.val - w.2.val at hdw
    change σ ≤ 1 - d.val at hd
    exact knot_distinct K
      (show z.1.val + a.val < z.1.val + d.val by linarith)
      (by linarith) (et.symm.trans (shift_eq K eq d.val))
  obtain ⟨δ,hδ,sep⟩ := dis.exists_cthickenings (cD.image cg) (cD.image ch).isClosed
  obtain ⟨F,g0,h1,hF⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_cthickening isClosed_cthickening sep
  refine ⟨min δ σ,F,lt_min hδ hs,min_le_right _ _,F.continuous,hF,?_⟩
  intro z a b gaps x
  have mem : (z,a,b) ∈ D := gaps
  have near (y : Space) (le : dist x y ≤ min δ σ) :
      dist (key K z x) (key K z y) ≤ δ := by
    simp only [key,Prod.dist_eq,dist_self,max_le_iff]
    exact ⟨hδ.le,hδ.le,le.trans (min_le_left _ _)⟩
  exact ⟨fun le => g0 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g mem) (near _ le)),
    fun le => h1 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem h mem) (near _ le))⟩

/-- One admissible ray can implement two independent modifications, using
the first modification at all red hits and the second at all blue hits. -/
theorem glue (ht : 0 < τ) (hs : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ R : Bool → FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ η) →
      ∃ S : FrameBase τ → ℝ → Space, Continuous S.uncurry ∧
      (∀ d u, S (topEdge d,u) = S (bottom d,u)) ∧
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (S p t) (secant K p.1 t) ≤ σ) ∧
      ∀ (p : FrameBase τ) (a b : Time) (r s : ℝ), Gaps p.1 a b σ →
        r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
        S p r = travel K (p.1,a) → S p s = travel K (p.1,b) →
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) := by
  obtain ⟨η,F,hη,le,cF,bounds,pick⟩ := selector K (τ := τ) hs
  refine ⟨η,hη,?_⟩
  intro R cR eR near
  let w (p : FrameBase τ) (r : ℝ) := F (key K p.1 (secant K p.1 r))
  have cw : Continuous w.uncurry := by
    have cs : Continuous (fun p : FrameBase τ × ℝ => secant K p.1.1 p.2) := by
      have hh := (secant_continuous K ht).comp
        (show Continuous (fun p : FrameBase τ × ℝ => (p.1.1,p.2)) from
          continuous_fst.fst.prodMk continuous_snd)
      exact hh
    have ca : Continuous (fun p : FrameBase τ × ℝ => K.curve p.1.1.1.val) :=
      K.continuous.comp continuous_fst.fst.fst.subtype_val
    have cd : Continuous (fun p : FrameBase τ × ℝ => p.1.1.2.val) :=
      continuous_fst.fst.snd.subtype_val
    exact cF.comp (ca.prodMk (cd.prodMk cs))
  let S (p : FrameBase τ) (r : ℝ) := (1-w p r) • R false p r + w p r • R true p r
  have cS : Continuous S.uncurry := by
    have hh := (((continuous_const (y := (1:ℝ))).sub cw).smul (cR false)).add (cw.smul (cR true))
    convert hh using 1
    funext p
    rfl
  have eS (d : Icc τ (1-τ)) (u : Bool → Time) :
      S (topEdge d,u) = S (bottom d,u) := by
    have e : first K (topEdge d) = first K (bottom d) := by
      simpa [first,topEdge,bottom] using K.periodic 0
    funext r
    have ew : w (topEdge d,u) r = w (bottom d,u) r := by
      change F (first K (topEdge d), d.val, secant K (topEdge d) r) =
        F (first K (bottom d), d.val, secant K (bottom d) r)
      rw [e, secant_periodic K d]
    simp only [S,ew,eR]
  have close (p : FrameBase τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (S p r) (secant K p.1 r) ≤ η := by
    have hw : w p r ∈ Icc (0 : ℝ) 1 := bounds _
    exact (convex_closedBall (secant K p.1 r) η)
      (show R false p r ∈ closedBall (secant K p.1 r) η from near false p r hr)
      (show R true p r ∈ closedBall (secant K p.1 r) η from near true p r hr)
      (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel _ _)
  refine ⟨S,cS,eS,fun p r hr => (close p r hr).trans le,?_⟩
  intro p a b r s gaps hr hs' hitA hitB
  have er : w p r = 0 := (pick p.1 a b gaps _).1
    (by rw [← hitA,dist_comm]; exact close p r hr)
  have eb : w p s = 1 := (pick p.1 a b gaps _).2
    (by rw [← hitB,dist_comm]; exact close p s hs')
  exact ⟨by simpa [S,er] using hitA,by simpa [S,eb] using hitB⟩

/-- Shorthand for the two scalar tests obtained by the signed winding argument. -/
abbrev SignedTests := TwoHits K

/-- The two independent rays and the two scalar level equations are imposed
at once. The annulus, the hit margins and the allowed perturbation are
fixed before choosing the positive interval of levels. -/
theorem twoRays (h : SignedTests K) :
    ∃ ρ τ σ η : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < η ∧
      ∀ lo hi : ℝ, 0 < lo → hi < 3/4 →
      ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      ∀ R : Bool → FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ η) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
      (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
      (∀ i p, C i p ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo hi) →
      ∃ (p : FrameBase τ) (a b : Time) (r s : ℝ),
        (∀ i, growth K hd hs p i * C i p = level i) ∧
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
  obtain ⟨δ,hd,hs,signs⟩ := growth_faces K pos small
  refine ⟨δ,hd,hs,?_⟩
  intro R cR eR near C cC eC bounds level hl
  let F (i : Bool) (p : FrameBase τ) := growth K hd hs p i * C i p - level i
  have cf (i) : Continuous (F i) :=
    ((growth_continuous K hd hs i).mul (cC i)).sub continuous_const
  have ef (i d u) : F i (topEdge d,u) = F i (bottom d,u) := by
    unfold F
    rw [growth_seam,eC]
  have neg (i : Bool) (p : FrameBase τ) (e : p.2 i = 0) : F i p < 0 :=
    sub_neg.mpr (((signs ht p i _ (bounds i p)).1 e).trans_le (hl i).1)
  have upper (i : Bool) (p : FrameBase τ) (e : p.2 i = 1) : 0 < F i p :=
    sub_pos.mpr ((hl i).2.trans_lt ((signs ht p i _ (bounds i p)).2 e))
  obtain ⟨S,cS,eS,nS,pick⟩ := combine R cR eR near
  obtain ⟨p,a,b,r,s,zeros,hg,rs,hr,hs',ha,hb,rest⟩ := all S cS eS nS F cf ef neg upper
  obtain ⟨fa,fb⟩ := pick p a b r s hg hr hs' ha hb
  refine ⟨p,a,b,r,s,fun i => sub_eq_zero.mp (zeros i),?_,hg,rs,hr,hs',fa,fb,rest⟩
  intro i
  have a0 : 0 < (p.2 i).val := (p.2 i).property.1.lt_of_ne (fun e =>
    (neg i p (Subtype.ext e.symm)).ne (zeros i))
  have a1 : (p.2 i).val < 1 := (p.2 i).property.2.lt_of_ne (fun e =>
    (upper i p (Subtype.ext e)).ne (zeros i).symm)
  have w : 0 < 1-2*δ := by linarith
  exact ⟨lt_add_of_pos_right _ (mul_pos w a0),
    by unfold gap; linarith [mul_lt_mul_of_pos_left a1 w]⟩

end
end Tame.Ray.Box
