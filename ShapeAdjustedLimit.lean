module

public import ShapeAdjusted
public import ShapeLimit

@[expose] public section

/-!
# Compactness for simultaneous path corrections

The two observed displacements tend to zero uniformly. A limit of
displaced records is therefore a record of the original path. The
field may vary freely with the index.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ) {L : Time → PairLevel}

set_option maxHeartbeats 1200000 in
private theorem adjusted_closed (cl : Continuous L) :
    IsClosed {y : (Bool → Space) × Time × TestPoint D.τ |
      y.2.2 ∈ (D.vary f (L y.2.1)).shifted (fun i _ => y.1 i) 1} := by
  have cu : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.1) := continuous_snd.fst
  have cx : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.2.1) := continuous_snd.snd.fst
  have cz := cx.fst
  have ct := cz.snd.subtype_val
  have ca : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.2.2.1) := continuous_snd.snd.snd.fst
  have cb : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
  have cr : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.2.2.2.2.1) := continuous_snd.snd.snd.snd.snd.fst
  have cs : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.2.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K D.ht)
  have cm (i) {r : (Bool → Space) × Time × TestPoint D.τ → ℝ} (hr : Continuous r) :
      Continuous (fun y => (D.vary f (L y.2.1)).moved (fun i _ => y.1 i) 1 i y.2.2.1 (r y)) := by
    have co : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ => y.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hh := ((D.vary_cont f cl i).comp ((cu.prodMk cx).prodMk hr)).sub (co.const_smul (1:ℝ))
    convert hh using 1
    funext y
    rfl
  have ch (i) : Continuous (fun y : (Bool → Space) × Time × TestPoint D.τ =>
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

private def adjustedWindow : Set (Time × TestPoint D.τ) :=
  univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)

private theorem compact_adjustedWindow : IsCompact D.adjustedWindow :=
  isCompact_univ.prod (isCompact_univ.prod
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))))

theorem adjusted_compactness (cl : Continuous L)
    {G : ℕ → FrameField D.τ} {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (bound : ∀ j i y, ∀ r ∈ Icc 0 (lastStation K), ‖G j i (y,r)‖ ≤ δ j)
    {u : ℕ → Time} {z : ℕ → TestPoint D.τ}
    (hit : ∀ j, z j ∈ (D.vary f (L (u j))).shifted (observed (G j) (u j) (z j).1) 1) :
    ∃ (b : Time) (x : (D.vary f (L b)).S) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 b) ∧ Tendsto (z ∘ φ) atTop (𝓝 x.val) := by
  have sub (j) : (u j,z j) ∈ D.adjustedWindow :=
    ⟨mem_univ _,mem_univ _,mem_univ _,mem_univ _,(hit j).2.2.2.1,(hit j).2.2.2.2.1⟩
  obtain ⟨⟨b,x⟩,_,φ,mono,conv⟩ :=
    D.compact_adjustedWindow.tendsto_subseq (x := fun j => (u j,z j)) sub
  let d (j : ℕ) (i : Bool) := G j i ((u j,(z j).1), D.value i (z j))
  have zero : Tendsto d atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply squeeze_zero_norm (fun j => bound j i _ _ ?_) small
    cases i
    · exact (hit j).2.2.2.1
    exact (hit j).2.2.2.2.1
  have hits (j) : z j ∈ (D.vary f (L (u j))).shifted (fun i _ => d j i) 1 := hit j
  have hx := (D.adjusted_closed f cl).mem_of_tendsto
    ((zero.comp mono.tendsto_atTop).prodMk_nhds conv)
    (Eventually.of_forall (fun j => hits (φ j)))
  change x ∈ (D.vary f (L b)).shifted (fun _ _ => 0) 1 at hx
  have base : x ∈ (D.vary f (L b)).S := by
    simpa only [shifted,moved,smul_zero,sub_zero,S,RawTest] using hx
  exact ⟨b,⟨x,base⟩,φ,mono,conv.fst_nhds,conv.snd_nhds⟩

theorem AdjustedMoves.limit {D : ConeTest K} {f : Schedule D.τ}
    (resp : D.AdjustedMoves f L) (cl : Continuous L)
    {G : ℕ → FrameField D.τ} {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (cg : ∀ j i, Continuous (G j i))
    (agree : ∀ j i u d a r, G j i ((u,topEdge d,a),r) = G j i ((u,bottom d,a),r))
    (bound : ∀ j i y, ∀ r ∈ Icc 0 (lastStation K), ‖G j i (y,r)‖ ≤ δ j)
    (Q : StageFrame → ℝ) (cq : Continuous Q)
    (neg : ∀ v, Q (0,v) < 0) (pos : ∀ v, 0 < Q (1,v)) :
    ∃ (b : Time) (x : (D.vary f (L b)).S) (φ : ℕ → ℕ) (u : ℕ → Time)
        (z : ℕ → TestPoint D.τ), StrictMono φ ∧ Tendsto u atTop (𝓝 b) ∧
        Tendsto z atTop (𝓝 x.val) ∧ ∀ j,
          z j ∈ (D.vary f (L (u j))).shifted (observed (G (φ j)) (u j) (z j).1) 1 ∧
          Q (u j,vertices K D.w (z j).1) = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small.eventually_lt_const D.he)
  let k (j : ℕ) := j + N
  have mk : StrictMono k := fun _ _ lt => Nat.add_lt_add_right lt N
  choose u z hit using fun j => resp (G (k j)) (cg _) (agree _)
    (fun i y r h => (bound (k j) i y r h).trans (hN _ (Nat.le_add_left _ _)).le)
    Q cq neg pos
  obtain ⟨b,x,φ,m,cu,cz⟩ := D.adjusted_compactness f cl (G := G ∘ k)
    (small.comp mk.tendsto_atTop) (fun j => bound _) (u := u) (z := z) (fun j => (hit j).1)
  exact ⟨b,x,k ∘ φ,u ∘ φ,z ∘ φ,mk.comp m,cu,cz,fun j => hit (φ j)⟩

end
end Tame.Ray.Box.ConeTest
