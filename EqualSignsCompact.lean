module

public import EqualSignsNear

@[expose] public section

/-!
# Uniformity on the closed product of four section intervals

The compact set of station pairs is used twice. First, all sufficiently
small displacements over a fixed neighborhood obey the same vanishing
criterion. Then, for a fixed correction, the second displacement may
be chosen small enough on a whole compact support.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I : Set Space} (D : ConeTest K)
  {X : Type} [TopologicalSpace X]

def sectionBox (I : Set Space) : Set FourPoints := {v | ∀ i, v i ∈ I}

theorem sectionBox_compact (sec : SectionInterval K P I) (hp : IsClosed P) :
    IsCompact (sectionBox I) := by
  have sub : I ⊆ range K.curve := by
    obtain ⟨t,_,e,_⟩ := sec
    rw [e]
    exact image_subset_range _ _
  have ci := (Ray.knot_compact K).of_isClosed_subset (sec.isClosed hp) sub
  simpa only [sectionBox,Set.pi,mem_univ,forall_const] using
    (isCompact_univ_pi (fun _ : Fin 4 => ci))

set_option maxHeartbeats 1000000 in
private theorem field_closed (G : X → Field)
    (cg : ∀ i, Continuous (fun t : X × FourPoints × ℝ => G t.1 i t.2)) :
    IsClosed {y : X × TestPoint D.τ | y.2 ∈ D.shifted (G y.1) 1} := by
  have cx : Continuous (fun y : X × TestPoint D.τ => y.2.1) := continuous_snd.fst
  have cz := cx.fst
  have ct := cz.snd.subtype_val
  have ca : Continuous (fun y : X × TestPoint D.τ => y.2.2.1) := continuous_snd.snd.fst
  have cb : Continuous (fun y : X × TestPoint D.τ => y.2.2.2.1) := continuous_snd.snd.snd.fst
  have cr : Continuous (fun y : X × TestPoint D.τ => y.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
  have cs : Continuous (fun y : X × TestPoint D.τ => y.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K D.ht)
  have pairC := pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce
  have cm (i) {r : X × TestPoint D.τ → ℝ} (hr : Continuous r) :
      Continuous (fun y => D.moved (G y.1) 1 i y.2.1 (r y)) := by
    have co := (cg i).comp (show Continuous (fun y : X × TestPoint D.τ => (y.1, vertices K D.w y.2.1, r y)) from
      continuous_fst.prodMk (((vertices_continuous K D.w).comp cx).prodMk hr))
    have hh := ((pairC i).comp (cx.prodMk hr)).sub (co.const_smul (1:ℝ))
    convert hh using 1
    funext y
    rfl
  have ch (i) : Continuous (fun y : X × TestPoint D.τ =>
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

private def samplesWindow : Set (TestPoint D.τ) :=
  univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)

private theorem samplesWindow_compact : IsCompact D.samplesWindow :=
  isCompact_univ.prod (isCompact_univ.prod
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)))

private theorem hit_window {F : Field} {z : TestPoint D.τ} (hz : z ∈ D.shifted F 1) :
    z ∈ D.samplesWindow :=
  ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

theorem lift_near {S : Set FourPoints} (compact : IsCompact S)
    (T : Set (TestPoint D.τ))
    (near : ∀ x : D.S, (D.base x).val ∈ S → T ∈ 𝓝 x.val) :
    ∃ U : Set FourPoints, IsOpen U ∧ S ⊆ U ∧ ∃ δ > (0:ℝ),
      ∀ F : Field, (∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F i (v,s)‖ ≤ δ) →
      ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∈ U → z ∈ T := by
  let B := Metric.closedBall (0 : Bool → Space) 1
  let G := fun d : Bool → Space => (fun i _ => d i : Field)
  let L := (B ×ˢ (D.samplesWindow \ interior T)) ∩
    {p : (Bool → Space) × TestPoint D.τ | p.2 ∈ D.shifted (G p.1) 1}
  have cg : ∀ i, Continuous (fun t : (Bool → Space) × FourPoints × ℝ => G t.1 i t.2) :=
    fun i => (continuous_apply i).comp continuous_fst
  have cl : IsCompact L := ((isCompact_closedBall _ _).prod
    (D.samplesWindow_compact.diff isOpen_interior)).inter_right (D.field_closed G cg)
  let f := fun p : (Bool → Space) × TestPoint D.τ => (p.1, vertices K D.w p.2.1)
  have cf : Continuous f := continuous_fst.prodMk
    ((vertices_continuous K D.w).comp continuous_snd.fst)
  have miss : {(0 : Bool → Space)} ×ˢ S ⊆ (f '' L)ᶜ := by
    rintro ⟨d,v⟩ ⟨hd,hv⟩ ⟨⟨a,z⟩,⟨⟨_,_,out⟩,hit⟩,e⟩
    obtain rfl : d = 0 := hd
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have real : z ∈ D.S := by
      change z ∈ D.shifted (G 0) 1 at hit
      simpa only [G,Pi.zero_apply,shifted,moved,smul_zero,sub_zero,ConeTest.S,RawTest] using hit
    exact out (mem_interior_iff_mem_nhds.mpr (near ⟨z,real⟩ hv))
  obtain ⟨W,U,op,ou,zero,sub,free⟩ := generalized_tube_lemma
    isCompact_singleton compact (cl.image cf).isClosed.isOpen_compl miss
  obtain ⟨d,hd,b⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (zero rfl))
  refine ⟨U,ou,sub,min 1 (d/2),by positivity,?_⟩
  intro F small z hz here
  let q := fun i => F i (vertices K D.w z.1,D.value i z)
  have hq : ‖q‖ ≤ min 1 (d/2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ min 1 (d/2))).mpr
    intro i
    apply small
    cases i
    · exact hz.2.2.2.1
    exact hz.2.2.2.2.1
  have vert : q ∈ W := b (by
    rw [Metric.mem_ball,dist_zero_right]
    exact hq.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd)))
  by_contra out
  apply free (a := f (q,z)) ⟨vert,here⟩
  have hit : z ∈ D.shifted (G q) 1 :=
    ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,hz.2.2.2.2.2⟩
  exact ⟨(q,z),⟨⟨by unfold B; rw [Metric.mem_closedBall,dist_zero_right];
                       exact hq.trans (min_le_left _ _),
      D.hit_window hz,fun h => out (interior_subset h)⟩,hit⟩,rfl⟩

theorem positive_near (F : ℝ → Field)
    (cf : ∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2))
    {Z : Set FourPoints} (closed : IsClosed Z)
    (near : ∀ x ∈ D.shifted (F 0) 1, vertices K D.w x.1 ∈ Z →
      ∀ᶠ z in 𝓝 x, ∀ e : ℝ, 0 < e → z ∉ D.shifted (F e) 1) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < e → ∀ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∉ Z := by
  by_contra bad
  rw [not_eventually] at bad
  push Not at bad
  let S := {e : ℝ | 0 < e ∧ ∃ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∈ Z}
  have clos : 0 ∈ closure S := mem_closure_iff_frequently.mpr bad
  obtain ⟨e,m,te⟩ := mem_closure_iff_seq_limit.mp clos
  choose z hit inside using fun n => (m n).2
  obtain ⟨x,_,φ,mono,tz⟩ := D.samplesWindow_compact.tendsto_subseq
    (x := z) (fun j => D.hit_window (hit j))
  have hx := (D.field_closed F cf).mem_of_tendsto
    ((te.comp mono.tendsto_atTop).prodMk_nhds tz)
    (Eventually.of_forall (fun j => hit (φ j)))
  have here : vertices K D.w x.1 ∈ Z := closed.mem_of_tendsto
    (((vertices_continuous K D.w).tendsto _).comp tz.fst_nhds)
    (Eventually.of_forall (fun j => inside (φ j)))
  obtain ⟨i,no⟩ := (tz.eventually (near x hx here)).exists
  exact no _ (m (φ i)).1 (hit (φ i))

end
end Tame.Ray.Box.ConeTest
