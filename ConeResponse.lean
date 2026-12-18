module

public import ConeTest

@[expose] public section

/-!
# Small perturbations and convergence of the two ray hits

The field is tested only on the compact family of vertex configurations
and the bounded interval of stations. In the closed graph of the perturbed
tests the fibre over zero is the original raw test.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem moved_cont (F : Field) (cf : ∀ i, Continuous (F i)) (ε : ℝ) (i : Bool) :
    Continuous (D.moved F ε i).uncurry := by
  have cp := pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce i
  have cv : Continuous (fun z : FrameBase D.τ × ℝ => (vertices K D.w z.1,z.2)) :=
    ((vertices_continuous K D.w).comp continuous_fst).prodMk continuous_snd
  have hh := cp.sub (((cf i).comp cv).const_smul ε)
  convert hh using 1
  funext z
  rfl

theorem moved_periodic (F : Field) (ε : ℝ)
    (se : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (i : Bool) (d : Icc D.τ (1-D.τ)) (u : Bool → Time) :
    D.moved F ε i (topEdge d,u) = D.moved F ε i (bottom d,u) := by
  funext r
  unfold moved
  rw [vertices_seam, pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η se]

theorem moved_small (F : Field) (cf : ∀ i, Continuous (F i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∀ i x, ∀ r ∈ Icc 0 (lastStation K),
      dist (D.moved F ε i x r) (pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x r) ≤ D.η := by
  let A := (range (vertices K (τ := D.τ) D.w)) ×ˢ Icc 0 (lastStation K)
  have ca : IsCompact A := (isCompact_range (vertices_continuous K D.w)).prod isCompact_Icc
  choose R pos bound using fun i => (ca.image (cf i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  have br (i : Bool) : R i ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨D.η / M, div_pos D.he hm, ?_⟩
  intro ε hε i x r hr
  have h : ‖F i (vertices K D.w x,r)‖ ≤ M :=
    (bound i _ (mem_image_of_mem _ (show (vertices K D.w x,r) ∈ A from
      ⟨mem_range_self _,hr⟩))).trans (br i)
  unfold moved
  rw [dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  exact (mul_le_mul_of_nonneg_left h hε.1.le).trans ((lt_div_iff₀ hm).mp hε.2).le

set_option maxHeartbeats 1200000 in
private theorem shifted_closed (F : Field) (cf : ∀ i, Continuous (F i)) :
    IsClosed {y : ℝ × TestPoint D.τ | y.2 ∈ D.shifted F y.1} := by
  have cx : Continuous (fun y : ℝ × TestPoint D.τ => y.2.1) := continuous_snd.fst
  have cz : Continuous (fun y : ℝ × TestPoint D.τ => y.2.1.1) := cx.fst
  have ct := cz.snd.subtype_val
  have ca : Continuous (fun y : ℝ × TestPoint D.τ => y.2.2.1) := continuous_snd.snd.fst
  have cb : Continuous (fun y : ℝ × TestPoint D.τ => y.2.2.2.1) := continuous_snd.snd.snd.fst
  have cr : Continuous (fun y : ℝ × TestPoint D.τ => y.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
  have cs : Continuous (fun y : ℝ × TestPoint D.τ => y.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K D.ht)
  have pairC := pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce
  have cm (i) {r : ℝ × TestPoint D.τ → ℝ} (hr : Continuous r) :
      Continuous (fun y => D.moved F y.1 i y.2.1 (r y)) :=
    ((pairC i).comp (cx.prodMk hr)).sub (continuous_fst.smul
      ((cf i).comp (((vertices_continuous K D.w).comp cx).prodMk hr)))
  have ch (i) : Continuous (fun y : ℝ × TestPoint D.τ =>
      growth K D.hw D.hs y.2.1 i * D.C i y.2.1) :=
    ((growth_continuous K D.hw D.hs i).mul (D.cc i)).comp cx
  simp only [shifted,mem_setOf_eq]
  simp only [Gaps,setOf_and,setOf_forall]
  refine (isClosed_iInter (fun i => isClosed_eq (ch i) continuous_const)).inter ?_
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


private theorem responses {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    (T : ℝ → Set X) (A : Set X) (compact : IsCompact A)
    (sub : ∀ ε, T ε ⊆ A) (closed : IsClosed {y : ℝ × X | y.2 ∈ T y.1})
    (hit : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, (T ε).Nonempty) :
    ∃ (u : ℕ → ℝ) (z : ℕ → X) (a : X), a ∈ T 0 ∧ (∀ j, 0 < u j) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 a) ∧ ∀ j, z j ∈ T (u j) := by
  obtain ⟨δ,hδ,hits⟩ := hit
  let u (j : ℕ) : ℝ := δ / 2 * (1 / ((j : ℝ) + 1))
  have small (j) : u j ∈ Ioo 0 δ := by
    refine ⟨by unfold u; positivity, ?_⟩
    have h : 1 / ((j : ℝ) + 1) ≤ 1 := by
      exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by positivity)
    exact (mul_le_of_le_one_right (half_pos hδ).le h).trans_lt (half_lt_self hδ)
  have lim : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
  choose z hz using fun j => hits (u j) (small j)

  obtain ⟨a,_,φ,mono,conv⟩ := compact.tendsto_subseq (x := z) (fun j => sub _ (hz j))
  have eps := lim.comp mono.tendsto_atTop
  have ha := closed.mem_of_tendsto (eps.prodMk_nhds conv)
    (Eventually.of_forall (fun j => hz (φ j)))
  exact ⟨u ∘ φ,z ∘ φ,a,ha,fun j => (small (φ j)).1,eps,conv,fun j => hz (φ j)⟩

private theorem shifted_zero (F : Field) : D.shifted F 0 = D.S := by
  simp only [shifted,moved,zero_smul,sub_zero,S,RawTest]

theorem responsive_of_small (hit : ∀ F : Field, (∀ i, Continuous (F i)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, (D.shifted F ε).Nonempty) : D.Responsive := by
  intro F cf
  let A : Set (TestPoint D.τ) :=
    univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)
  have ca : IsCompact A :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)))

  have sub (ε) : D.shifted F ε ⊆ A := by
    intro z hz
    exact ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩
  obtain ⟨u,z,a,ha,hu,lim,conv,hz⟩ :=
    responses (D.shifted F) A ca sub (D.shifted_closed F cf) (hit F cf)
  rw [D.shifted_zero] at ha
  exact ⟨u,z,⟨a,ha⟩,hu,lim,conv,hz⟩

end
end Tame.Ray.Box.ConeTest
