module

public import ConeTest

@[expose] public section

/-!
# Time-dependent perturbations along paths of levels

Use one continuous red-blue selector for the entire auxiliary cube.
This keeps the glued ray continuous in path time while allowing the
two component rays to move independently. The face and capture estimates
only involve the original frame coordinates.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ σ : ℝ}

private theorem field_shift_eq {x y : ℝ} (h : K.curve x = K.curve y) (c : ℝ) :
    K.curve (x+c) = K.curve (y+c) := by
  have eq : Int.fract x = Int.fract y :=
    K.embedded ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      ((knot_fract K x).trans (h.trans (knot_fract K y).symm))
  have aux (u : ℝ) : K.curve (Int.fract u + c) = K.curve (u+c) := by
    rw [Int.fract, sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u+c) ⌊u⌋
  rw [← aux x,← aux y,eq]

private def fieldKey (z : Base τ) (x : Space) := (first K z,z.2.val,x)

private theorem field_selector (hs : 0 < σ) :
    ∃ (η : ℝ) (F : Space × ℝ × Space → ℝ), 0 < η ∧ η ≤ σ ∧ Continuous F ∧
      (∀ y, F y ∈ Icc (0 : ℝ) 1) ∧
      ∀ (z : Base τ) (a b : Time), Gaps z a b σ →
      ∀ x : Space, (dist x (travel K (z,a)) ≤ η → F (fieldKey K z x) = 0) ∧
        (dist x (travel K (z,b)) ≤ η → F (fieldKey K z x) = 1) := by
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
  let g (p : Base τ × Time × Time) := fieldKey K p.1 (travel K (p.1,p.2.1))
  let h (p : Base τ × Time × Time) := fieldKey K p.1 (travel K (p.1,p.2.2))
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
      (by linarith) (et.symm.trans (field_shift_eq K eq d.val))
  obtain ⟨δ,hδ,sep⟩ := dis.exists_cthickenings (cD.image cg) (cD.image ch).isClosed
  obtain ⟨F,g0,h1,hF⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_cthickening isClosed_cthickening sep
  refine ⟨min δ σ,F,lt_min hδ hs,min_le_right _ _,F.continuous,hF,?_⟩
  intro z a b gaps x
  have mem : (z,a,b) ∈ D := gaps
  have near (y : Space) (le : dist x y ≤ min δ σ) :
      dist (fieldKey K z x) (fieldKey K z y) ≤ δ := by
    simp only [fieldKey,Prod.dist_eq,dist_self,max_le_iff]
    exact ⟨hδ.le,hδ.le,le.trans (min_le_left _ _)⟩
  exact ⟨fun le => g0 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g mem) (near _ le)),
    fun le => h1 (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem h mem) (near _ le))⟩

/-- Glue two perturbations with a common auxiliary parameter space. The
weight depends only on the base and the unperturbed secant position. -/
theorem glue_fields {A : Type} [TopologicalSpace A] (ht : 0 < τ) (hs : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ R : Bool → Base τ × A → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ η) →
      ∃ S : Base τ × A → ℝ → Space, Continuous S.uncurry ∧
      (∀ d u, S (topEdge d,u) = S (bottom d,u)) ∧
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (S p t) (secant K p.1 t) ≤ σ) ∧
      ∀ (p : Base τ × A) (a b : Time) (r s : ℝ), Gaps p.1 a b σ →
        r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
        S p r = travel K (p.1,a) → S p s = travel K (p.1,b) →
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) := by
  obtain ⟨η,F,hη,le,cF,bounds,pick⟩ := field_selector K (τ := τ) hs
  refine ⟨η,hη,?_⟩
  intro R cR eR near
  let w (p : Base τ × A) (r : ℝ) := F (fieldKey K p.1 (secant K p.1 r))
  have cw : Continuous w.uncurry := by
    have cs : Continuous (fun p : (Base τ × A) × ℝ => secant K p.1.1 p.2) := by
      have hh := (secant_continuous K ht).comp
        (show Continuous (fun p : (Base τ × A) × ℝ => (p.1.1,p.2)) from continuous_fst.fst.prodMk continuous_snd)
      exact hh
    have ca : Continuous (fun p : (Base τ × A) × ℝ => K.curve p.1.1.1.val) :=
      K.continuous.comp continuous_fst.fst.fst.subtype_val
    have cd : Continuous (fun p : (Base τ × A) × ℝ => p.1.1.2.val) := continuous_fst.fst.snd.subtype_val
    exact cF.comp (ca.prodMk (cd.prodMk cs))
  let S (p : Base τ × A) (r : ℝ) := (1-w p r) • R false p r + w p r • R true p r
  have cS : Continuous S.uncurry := by
    have hh := (((continuous_const (y := (1:ℝ))).sub cw).smul (cR false)).add (cw.smul (cR true))
    convert hh using 1
    funext p
    rfl
  have eS (d : Icc τ (1-τ)) (u : A) :
      S (topEdge d,u) = S (bottom d,u) := by
    have e : first K (topEdge d) = first K (bottom d) := by
      simpa [first,topEdge,bottom] using K.periodic 0
    funext r
    have ew : w (topEdge d,u) r = w (bottom d,u) r := by
      change F (first K (topEdge d), d.val, secant K (topEdge d) r) =
        F (first K (bottom d), d.val, secant K (bottom d) r)
      rw [e, secant_periodic K d]
    simp only [S,ew,eR]
  have close (p : Base τ × A) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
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

end
end Tame.Ray.Box

namespace Tame.Ray.Box
open Set
noncomputable section

set_option maxHeartbeats 800000 in
theorem wide_path_fields (K : Knot) (h : ManyHits K (Option Bool)) :
    ∃ ρ τ σ η : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ 0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < η ∧
      ∀ lo hi : ℝ, 0 < lo → hi < 3/4 →
      ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2),
      δ ≤ lo ∧ Captures K τ lo hi δ ∧
      ∀ R : Bool → Time × FrameBase τ → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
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
        F (u,p) = 0 ∧ (∀ i, growth K hd hs p i * C i p = L u i) ∧
        (∀ i, gap δ p i ∈ Ioo δ (1-δ)) ∧
        Gaps p.1 a b σ ∧ σ ≤ |r-s| ∧
        r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
        R false (u,p) r = travel K (p.1,a) ∧ R true (u,p) s = travel K (p.1,b) ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
        ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s := by
  obtain ⟨ρ,hp,hρ,τ,σ,ht,hτ,hσ,all⟩ := h
  obtain ⟨η,hη,combine⟩ := glue_fields K (A := Option Bool → Time) ht hσ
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
  let Q (i : Bool) (z : PathCube τ) := R i (pathTime z,dropTime z)
  have cQ (i : Bool) : Continuous (Q i).uncurry :=
    (cR i).comp (((ct.prodMk cp).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨T,cT,eT,nT,pick⟩ := combine Q cQ
    (fun i d u => eR i (u none) d (fun j => u (some j)))
    (fun i z => near i (pathTime z,dropTime z))
  obtain ⟨z,a,b,r,s,zeros,hg,rs,hr,hs',ha,hb,rest⟩ :=
    all T cT eT nT G cg eg neg upper
  obtain ⟨fa,fb⟩ := pick z a b r s hg hr hs' ha hb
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
