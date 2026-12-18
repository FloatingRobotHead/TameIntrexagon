module

public import ShapePair

@[expose] public section

/-! Compactness and limiting records when the model parameters, errors and
physical fields vary together along a path of levels. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ) {L : Time → PairLevel}

set_option maxHeartbeats 1200000 in
private theorem vary_closed (cl : Continuous L) (G : PathField) (cg : ∀ i, Continuous (G i)) :
    IsClosed {y : ℝ × Time × TestPoint D.τ |
      y.2.2 ∈ (D.vary f (L y.2.1)).shifted (slice G y.2.1) y.1} := by
  have cu : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.1) := continuous_snd.fst
  have cx : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.2.1) := continuous_snd.snd.fst
  have cz := cx.fst
  have ct := cz.snd.subtype_val
  have ca : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.2.2.1) := continuous_snd.snd.snd.fst
  have cb : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
  have cr : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.2.2.2.2.1) := continuous_snd.snd.snd.snd.snd.fst
  have cs : Continuous (fun y : ℝ × Time × TestPoint D.τ => y.2.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K D.ht)
  have cm (i) {r : ℝ × Time × TestPoint D.τ → ℝ} (hr : Continuous r) :
      Continuous (fun y => (D.vary f (L y.2.1)).moved (slice G y.2.1) y.1 i y.2.2.1 (r y)) :=
    ((D.vary_cont f cl i).comp ((cu.prodMk cx).prodMk hr)).sub (continuous_fst.smul
      ((cg i).comp ((cu.prodMk ((vertices_continuous K D.w).comp cx)).prodMk hr)))
  have ch (i) : Continuous (fun y : ℝ × Time × TestPoint D.τ =>
      growth K D.hw D.hs y.2.2.1 i * D.C i y.2.2.1) :=
    ((growth_continuous K D.hw D.hs i).mul (D.cc i)).comp cx
  simp only [shifted,mem_setOf_eq,vary]
  simp only [Gaps,setOf_and,setOf_forall]
  refine (isClosed_iInter (fun i => isClosed_eq (ch i)
    ((continuous_apply i).comp (cl.comp cu)))).inter ?_
  refine (IsClosed.inter (isClosed_le continuous_const ca.subtype_val)
    (IsClosed.inter (isClosed_le continuous_const (ct.sub ca.subtype_val))
      (IsClosed.inter (isClosed_le continuous_const (cb.subtype_val.sub ct))
        (isClosed_le continuous_const (continuous_const.sub cb.subtype_val))))).inter ?_
  refine (isClosed_le continuous_const (cr.sub cs).abs).inter ?_
  refine (isClosed_Icc.preimage cr).inter ((isClosed_Icc.preimage cs).inter ?_)
  refine (isClosed_eq (cm false cr) ((travel_continuous K).comp (cz.prodMk ca))).inter ?_
  refine (isClosed_eq (cm true cs) ((travel_continuous K).comp (cz.prodMk cb))).inter ?_
  have cpr := cp.comp (cz.prodMk cr)
  have cps := cp.comp (cz.prodMk cs)
  have hr := isClosed_le (continuous_const (y := D.ρ^2/2)) cpr
  have hs := isClosed_le (continuous_const (y := D.ρ^2/2)) cps
  exact hr.inter hs

private theorem vary_zero (G : PathField) (u : Time) :
    (D.vary f (L u)).shifted (slice G u) 0 = (D.vary f (L u)).S := by
  simp only [shifted,moved,zero_smul,sub_zero,S,RawTest]

private def window : Set (Time × TestPoint D.τ) :=
  univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)

private theorem compact_window : IsCompact D.window :=
  isCompact_univ.prod (isCompact_univ.prod
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))))

theorem sweep_compact (cl : Continuous L) : IsCompact (D.sweep f L) := by
  let A := {y : Time × TestPoint D.τ | y.2 ∈ (D.vary f (L y.1)).S}
  have closed : IsClosed A := by
    let G : PathField := fun _ _ => 0
    have h := (D.vary_closed f cl G (fun _ => continuous_const)).preimage
      (show Continuous (fun y : Time × TestPoint D.τ => ((0:ℝ), y)) from
        continuous_const.prodMk continuous_id)
    simpa only [preimage_setOf_eq, D.vary_zero] using h
  have ca : IsCompact A := by
    apply (compact_window D).of_isClosed_subset closed
    intro y hy
    exact ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,hy.2.2.2.1,hy.2.2.2.2.1⟩
  have cp : Continuous (projectTest K (τ := D.τ) D.w) :=
    continuous_fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.fst)
  have eq : D.sweep f L = projectTest K D.w '' A := by
    ext ⟨u,v⟩
    constructor
    · change v ∈ (D.vary f (L u)).B → _
      rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(u,z),hz,rfl⟩
    · rintro ⟨⟨t,z⟩,hz,h⟩
      change (t,vertices K D.w z.1) = (u,v) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨z.1,⟨z,hz,rfl⟩,rfl⟩
  rw [eq]
  exact ca.image cp

theorem limit_moves (cl : Continuous L) (cross : D.Moves f L) : D.LimitMoves f L := by
  intro G cg Q cq h₀ h₁
  obtain ⟨δ,hδ,hit⟩ := cross G cg Q cq h₀ h₁
  obtain ⟨e,_,small,lim⟩ := exists_seq_strictAnti_tendsto' hδ
  choose u z hz using fun j => hit (e j) (small j)
  have sub (j) : (u j,z j) ∈ D.window :=
    ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,(hz j).1.2.2.2.1,(hz j).1.2.2.2.2.1⟩
  obtain ⟨⟨b,x⟩,_,φ,mono,conv⟩ := D.compact_window.tendsto_subseq (x := fun j => (u j,z j)) sub
  have eps := lim.comp mono.tendsto_atTop
  have hx := (D.vary_closed f cl G cg).mem_of_tendsto (eps.prodMk_nhds conv)
    (Eventually.of_forall (fun j => (hz (φ j)).1))
  change x ∈ (D.vary f (L b)).shifted (slice G b) 0 at hx
  rw [D.vary_zero] at hx
  exact ⟨e ∘ φ,u ∘ φ,z ∘ φ,b,⟨x,hx⟩,fun j => (small (φ j)).1,eps,
    conv.fst_nhds,conv.snd_nhds,fun j => hz (φ j)⟩

end
end Tame.Ray.Box.ConeTest
