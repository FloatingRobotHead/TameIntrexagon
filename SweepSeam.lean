module

public import SweepCrossFamily
public import SweepReciprocal

@[expose] public section

/-!
# Keep the cross-pair spacing and the seam through the pinned array

Adapted from cone_series_with_seam and ScaleArray.seamed.
At every level take the widths and the error budget supplied by
wide_cross_family.  Their spacing and radius bounds are independent of
the frame and of the shape.  Selection, pinning and the chart argument
are unchanged.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section

set_option maxHeartbeats 2800000 in
theorem cone_series_with_spacing {K : Knot} (h : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) (bad : ¬ OpenPairs K) :
    ∃ H a : ℝ, 0 < H ∧ H < 3/4 ∧ 0 < a ∧
    ∀ T : ℕ → PairLevel, Function.Injective T → (∀ n i, T n i ∈ Ioc 0 H) →
    ArbitrarilySmall T → ∀ q : ℕ → Shape, (∀ n, (q n).Safe a) → ∀ budget : ℕ → ℝ, (∀ n, 0 < budget n) →
    ∀ L : Set (Set Space), L.Countable → ∃ R : ℕ → ConeTest K, Controlled T R budget L ∧
      (∀ n i d u, (R n).E i (topEdge d,u) = (R n).E i (bottom d,u)) ∧
      (∀ n, CrossSpacing K (R n).ρ (R n).τ (R n).σ (R n).η ∧ 2*(R n).η < (R 0).σ/8) ∧
      ∀ n, (R n).p = (q n).p ∧ (R n).μ = (q n).μ ∧ (R n).κ = (q n).κ := by
  obtain ⟨τ,σ,c,ρ,δ,a,H,tol,ht,hc,he,ht',hσ,ha,hH,hH',hρ,cross,thin,htol,go⟩ :=
    wide_cross_family K h
  refine ⟨H,a,hH,hH',ha,?_⟩
  intro T inj inside tiny q safe budget pos L cl
  let lo (n : ℕ) := min (T n false) (T n true)
  have hlo (n) := lt_min (inside n false).1 (inside n true).1
  have hl (n) : T n ∈ levelsIn (lo n) H := by
    intro i
    refine ⟨?_,(inside n i).2⟩
    cases i
    · exact min_le_left _ _
    exact min_le_right _ _
  have low (n) := (hl n false).1.trans (inside n false).2
  choose W hw hs trim cap run using fun n => go (lo n) (hlo n) (low n)
  choose A ca sa cover using fun k => Rear.straddling_cover K (hw k) (hs k) ht L cl
  obtain ⟨D,cd,sd,lim⟩ := Rear.coalescent_cover K ht L cl
  let U (k : ℕ) := A k ∪ D
  have count (k) : (U k).Countable := (ca k).union cd
  have small (k) : ∀ V ∈ U k, IsCompact V ∧ IsTotallyDisconnected V :=
    fun V hV => hV.elim (sa k V) (sd V)
  obtain ⟨C,cc,sc,bc,sel,single,ctrl,compat,miss⟩ :=
    choose_all_grid_weights K ht W hw hs bad T (fun n i => (inside n i).1) U count small
  have rear (k n i x) (eq : growth K (hw k) (hs k) x i * C k i x = T n i) :
      Rear.Straddling K (hw k) (hs k) L x := by
    apply cover k x
    rintro h
    obtain ⟨V,hv,hx⟩ := mem_sUnion.mp h
    exact single k n i x eq (mem_sUnion.mpr ⟨V,Or.inl hv,hx⟩)
  choose E ce se be sp using fun k => level_selection (σ := σ) K ht (hw k) (hs k)
    (lt_min (htol _ (safe k)) (pos k)) hc (q k).p (q k).μ (q k).κ no (cc k) (sel k)
  have be' (k) : Budget K (E k) (tol (q k)) :=
    fun i x r hr => (lt_min_iff.mp (be k i x r hr)).1
  let R (n : ℕ) : ConeTest K :=
    ⟨τ,W n,ρ,σ,c,δ,(q n).p,(q n).μ,(q n).κ,hw n,hs n,ht,hc,he,E n,ce n,C n,cc n,T n⟩
  have marked (n : ℕ) : Marked (R n) := by
    obtain ⟨resp,sol⟩ := (run n (C n) (cc n) (sc n) (bc n)).1
      (q n) (safe n) (E n) (ce n) (se n) (be' n) (T n) (hl n)
    have selected : ∀ z ∈ (R n).S, Selected K (hw n) (hs n) z.1 :=
      fun z hz => sel n n z.1 hz.1
    have lab : Labelled K (hw n) (hs n) (R n).S := by
      apply labelled_test (R n).compact selected
      · exact fun z hz => ⟨_,_,_,_,_,(sol z hz).2.1.fit⟩
      · exact fun z hz => (sol z hz).2.2
      exact fun z hz => sp n n z.1 hz.1 _ _ _ _ (sol z hz).2.1 (sol z hz).2.2
    refine ⟨⟨resp,fun z hz => (sol z hz).2.1,fun z hz => (sol z hz).1,lab,
      fun z hz => (selected z hz).1⟩,?_,fun z hz => (sol z hz).2.2,bc n⟩
    intro z hz col
    obtain ⟨_,_,_,test⟩ := ctrl n
    have fit : HasFit K (timesOf (hw n) (hs n) z) := ⟨_,_,_,_,_,(sol z hz).2.1.fit⟩
    exact ((test n false z.1 (hz.1 false)).2 (fit_completed fit (sol z hz).2.2 col) col).1
  have charts : CommonCharts T R := by
    intro s
    obtain ⟨k,r,f,bf,r0,rs,levels,into,back⟩ :=
      shape_patch (σ := σ) (ρ := ρ) ht hc he tol htol q safe T inj lo W hw hs cap hl
        C cc sc bc compat E ce se be' s
    let B : ConeTest K := ⟨τ,W k,ρ,σ,c,δ,0,0,0,hw k,hs k,ht,hc,he,0,
      fun _ => continuous_const,C k,cc k,fun _ => H⟩
    obtain ⟨tests,cross⟩ := run k (C k) (cc k) (sc k) (bc k)
    refine ⟨B,f,lo k,H,r,r0,rs,levels,into,back,?_,(ctrl k).reindex r,?_,cross f⟩
    · intro l hl z hz
      obtain ⟨_,fit,ah⟩ :=
        (tests _ (bf l).1 (f.E l) (f.ce l) (f.seam l) (bf l).2 l hl).2 z hz
      exact ⟨hz.1,⟨_,_,_,_,_,fit.fit⟩,ah⟩
    exact fun z hz => sel k (r 0) z.1 hz.1
  obtain ⟨hp,_,hm,_,hk,hk'⟩ := safe 0
  refine ⟨R,⟨⟨marked,fun _ => rfl,charts,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,
    ht',hσ,hρ,hp.1,hm,hk.1,hk'⟩,fun n i x r hr => (lt_min_iff.mp (be n i x r hr)).2,
    fun n z hz => rear n n true z.1 (hz.1 true),?_,?_⟩,se,(fun _ => ⟨cross,thin⟩),fun _ => ⟨rfl,rfl,rfl⟩⟩
  · intro n x l front rear' col key
    apply lim x l front rear' col
    intro h
    obtain ⟨V,hv,hx⟩ := mem_sUnion.mp h
    apply Set.disjoint_left.mp (miss n true 0 V (Or.inr hv)) key
    exact ⟨_,hx,Rear.physicalKey_boundaryKey K (W 0) x l⟩
  intro m ε hε
  have widths (d : ℝ) (hd : 0 < d) : ∃ k, W k ≤ d := by
    obtain ⟨k,hk⟩ := tiny d hd
    exact ⟨k,(trim k).trans ((hl k false).1.trans (hk false).le)⟩
  obtain ⟨d,hd,bound⟩ := first_gap_small K ht hH' hw hs widths cc bc compat
    (inside m true).1 (inside m true).2
    (fun a x eq => (rear a m true x eq).good) ε hε
  refine ⟨d,hd,?_⟩
  intro n eq lt z hz
  apply bound n z.1 ((hz.1 true).trans eq)
  exact (hz.1 false).symm ▸ (show T n false ∈ Ioo 0 d from ⟨(inside n false).1,lt⟩)


namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)}

theorem with_spacing (h : ManyHits K (Option Bool)) (no : ¬ HasTrefoilHexagon K)
    {L : Set (Set Space)} (cl : L.Countable) : ∃ A : ScaleArray K L, A.Seamed ∧ A.Reciprocal ∧
    ∀ m n k, let D := A.test m n k
             CrossSpacing K D.ρ D.τ D.σ D.η ∧ 2*D.η < (A.R 0).σ/8 := by
  obtain ⟨H,a,pos,small,ha,go⟩ := cone_series_with_spacing h no (no_openPairs_continuous no)
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms,ratios⟩ := triple_shapes_spaced ha
  obtain ⟨R,c,periodic,spacing,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos) (array_tiny pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1) L cl
  obtain ⟨P,I,J,b,pin⟩ := c.toSeries.pinned no (array_tiny pos)
  refine ⟨⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,?_,?_,p0,μ0,fun m n _ he => c.short_front m n he,
    pin.trim c pos,pin.signs c.toSeries⟩,fun m n k => periodic (cell m n k),ratios,fun m n k => spacing (cell m n k)⟩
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

end ScaleArray
end
end Tame.Ray.Box
