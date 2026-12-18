module

public import ClosedTests

@[expose] public section

/-! Compactness of raw tests along continuous paths of target levels. -/
namespace Tame.Ray.Split
open Set Box
noncomputable section

set_option maxHeartbeats 1200000 in
theorem path_compact (K : Knot) {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) {c : ℝ} (hc : 0 < c) (η p μ : ℝ) (κ : Time)
    (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i))
    (L : Time → Bool → ℝ) (cl : Continuous L) :
    IsCompact {y : Time × TestPoint τ | y.2 ∈ RawTest K hw hs ρ σ c η p μ κ E C (L y.1)} := by
  let D : Set (TestPoint τ) :=
    univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)
  have dc : IsCompact D :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)))
  apply ((isCompact_univ (X := Time)).prod dc).of_isClosed_subset
  · have cx : Continuous (fun z : Time × TestPoint τ => z.2.1) := continuous_snd.fst
    have cz : Continuous (fun z : Time × TestPoint τ => z.2.1.1) := cx.fst
    have ct : Continuous (fun z : Time × TestPoint τ => z.2.1.1.2.val) := cz.snd.subtype_val
    have ca : Continuous (fun z : Time × TestPoint τ => z.2.2.1) := continuous_snd.snd.fst
    have cb : Continuous (fun z : Time × TestPoint τ => z.2.2.2.1) := continuous_snd.snd.snd.fst
    have cr : Continuous (fun z : Time × TestPoint τ => z.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
    have cs : Continuous (fun z : Time × TestPoint τ => z.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd
    have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
    have pairC := pair_cont K hw hs p μ κ E ht hc η ce
    have ch (i) : Continuous (fun z : Time × TestPoint τ => growth K hw hs z.2.1 i * C i z.2.1) :=
      ((growth_continuous K hw hs i).mul (cc i)).comp cx
    simp only [RawTest,mem_setOf_eq]
    simp only [Gaps,setOf_and,setOf_forall]
    refine (isClosed_iInter (fun i => isClosed_eq (ch i)
      ((continuous_apply i).comp (cl.comp continuous_fst)))).inter ?_
    refine (IsClosed.inter (isClosed_le continuous_const ca.subtype_val)
      (IsClosed.inter (isClosed_le continuous_const (ct.sub ca.subtype_val))
        (IsClosed.inter (isClosed_le continuous_const (cb.subtype_val.sub ct))
          (isClosed_le continuous_const (continuous_const.sub cb.subtype_val))))).inter ?_
    refine (isClosed_le continuous_const (cr.sub cs).abs).inter ?_
    refine (isClosed_Icc.preimage cr).inter ((isClosed_Icc.preimage cs).inter ?_)
    refine (isClosed_eq ((pairC false).comp (cx.prodMk cr))
      ((travel_continuous K).comp (cz.prodMk ca))).inter ?_
    refine (isClosed_eq ((pairC true).comp (cx.prodMk cs))
      ((travel_continuous K).comp (cz.prodMk cb))).inter ?_
    have cpr := cp.comp (cz.prodMk cr)
    have cps := cp.comp (cz.prodMk cs)
    have hr := isClosed_le (continuous_const (y := ρ^2/2)) cpr
    have hs := isClosed_le (continuous_const (y := ρ^2/2)) cps
    exact hr.inter hs
  intro z hz
  exact ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

end
end Tame.Ray.Split
