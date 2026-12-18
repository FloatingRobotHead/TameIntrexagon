module

public import FrameMotion
public import ProjectedGerm
public import MatchPair
public import PatchLocal

/-!
# From a transverse field to two embedded crossing annuli

Use the same signed interval on both source sheets and map the
two displacements to Euclidean coordinates. Only the ordered double
locus enters the tube computation. It embeds the source parameter
even if distinct points of the image have the same Euclidean coordinates.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower Filter
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X] {K : Tower.Complex V}
  {U : Set X} {q : X → R3} {f : StandardDisk → X} {v : V → R3}
  {e : StandardDisk ≃ₜ ↥K.points} {Z : Set (Coords V)}

theorem center_scale {P : ℝ → Prop} (p : ∀ᶠ r in 𝓝 (0:ℝ), P r) :
    ∃ r : I → ℝ, Continuous r ∧ Injective r ∧ r halfLevel = 0 ∧ ∀ t, P (r t) := by
  obtain ⟨O,inc,op,h⟩ := mem_nhds_iff.mp p
  let w (p : T × I × I) := p.2.1.val - halfLevel.val
  have c : Continuous w := continuous_snd.fst.subtype_val.sub continuous_const
  obtain ⟨a,ea,ah,s⟩ := shrink_tube (op.preimage c) (fun i => by
    change halfLevel.val - halfLevel.val ∈ O
    rwa [sub_self])
  refine ⟨fun t => (a t).val - halfLevel.val,ea.continuous.subtype_val.sub continuous_const,
    fun _ _ eq => ea.injective (Subtype.ext (sub_left_inj.mp eq)),?_,?_⟩
  · simp only [ah,sub_self]
  · exact fun t => inc (s 0 t t)

def tubeMap (v : V → R3) (G : Coords V → Coords V) (p : Coords V × ℝ × ℝ) :=
  combine v p.1.1 + p.2.1 • combine v (G p.1).1 + p.2.2 • combine v (G p.1).2

structure TubeField (v : V → R3) (Z : Set (Coords V)) (G : Coords V → Coords V)
    (K : Tower.Complex V) : Prop where
  cont : ContinuousOn G Z
  small : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ Z, x.1 + r • (G x).1 ∈ K.points ∧
    x.2 + r • (G x).2 ∈ K.points
  loc : ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)), InjOn (tubeMap v G) (O ∩ (Prod.fst ⁻¹' Z))

variable {G : Coords V → Coords V}

omit [T2Space X] in
theorem TubeField.germ (H : TubeField v (doubleCoords e f) G K)
    (lin : ∀ z, q (f z) = affine v (e z))
    (C : CappedCircles f U) {i j : C.L} (ne : i ≠ j)
    (same : range (f ∘ C.γ i) = range (f ∘ C.γ j)) :
    Nonempty (ProjectedGerm q f (C.γ i) (C.γ j)) := by
  obtain ⟨η,cη,other,dis,agree⟩ := C.mate ne same
  obtain ⟨r,cr,ir,rh,small⟩ := center_scale H.small
  let x (s) := pairCoords e (C.γ i s,η s)
  have cx : Continuous x := (e.continuous.comp (C.emb i).continuous).subtype_val.prodMk
    (e.continuous.comp cη).subtype_val
  have ix : Injective x := fun s t h =>
    (C.emb i).injective (e.injective (Subtype.ext (congrArg Prod.fst h)))
  have mem (s) : x s ∈ doubleCoords e f := ⟨(C.γ i s,η s),⟨dis s,(agree s).symm⟩,rfl⟩
  have cg : Continuous (G ∘ x) := H.cont.comp_continuous cx mem
  let A (p : T × I) : ↥K.points :=
    ⟨(x p.1).1 + r p.2 • (G (x p.1)).1,(small p.2 _ (mem p.1)).1⟩
  let B (p : T × I) : ↥K.points :=
    ⟨(x p.1).2 + r p.2 • (G (x p.1)).2,(small p.2 _ (mem p.1)).2⟩
  have ca : Continuous A := ((cx.fst.comp continuous_fst).add
    ((cr.comp continuous_snd).smul (cg.fst.comp continuous_fst))).subtype_mk _
  have cb : Continuous B := ((cx.snd.comp continuous_fst).add
    ((cr.comp continuous_snd).smul (cg.snd.comp continuous_fst))).subtype_mk _
  have left (s) : (e.symm ∘ A) (s,halfLevel) = C.γ i s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [A,rh,zero_smul,add_zero]; rfl)
  have right (s) : (e.symm ∘ B) (s,halfLevel) = η s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [B,rh,zero_smul,add_zero]; rfl)
  let w := Prod.map x (Prod.map r r)
  have cw : Continuous w := cx.prodMap (cr.prodMap cr)
  have iw : Injective w := ix.prodMap (ir.prodMap ir)
  have cv : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have ck : Continuous (tubeMap v G ∘ w) :=
    ((cv.comp (cx.fst.comp continuous_fst)).add
      ((cr.comp continuous_snd.fst).smul (cv.comp (cg.fst.comp continuous_fst)))).add
      ((cr.comp continuous_snd.snd).smul (cv.comp (cg.snd.comp continuous_fst)))
  refine ⟨⟨e.symm ∘ A,e.symm ∘ B,e.symm.continuous.comp ca,e.symm.continuous.comp cb,
    left,(congrArg range (funext right)).trans other,fun s => (congrArg f (right s)).trans (agree s),
    tubeMap v G ∘ w,ck,?_,?_,?_⟩⟩
  · intro s t
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + r t • combine v (G (x s)).1 + r halfLevel •
      combine v (G (x s)).2 = combine v ((x s).1 + r t • (G (x s)).1)
    rw [rh,zero_smul,add_zero,motion_combine]
  · intro s t
    have eq : combine v (x s).1 = combine v (x s).2 :=
      (lin (C.γ i s)).symm.trans ((congrArg q (agree s).symm).trans (lin (η s)))
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + r halfLevel • combine v (G (x s)).1 + r t •
      combine v (G (x s)).2 = combine v ((x s).2 + r t • (G (x s)).2)
    rw [rh,zero_smul,add_zero,eq,motion_combine]
  intro s
  obtain ⟨O,ho,inj⟩ := H.loc _ (mem s)
  have hh : w (s,halfLevel,halfLevel) = (x s,0,0) := by
    change (x s,r halfLevel,r halfLevel) = _
    rw [rh]
  rw [← hh] at ho
  refine ⟨w ⁻¹' O,cw.continuousAt.preimage_mem_nhds ho,?_⟩
  exact fun a ha b hb h => iw (inj (show w a ∈ _ from ⟨ha,mem a.1⟩)
    (show w b ∈ _ from ⟨hb,mem b.1⟩) h)

theorem TubeField.transverse (H : TubeField v (doubleCoords e f) G K)
    (lin : ∀ z, q (f z) = affine v (e z))
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (two : AtMostTwo f) (C : CappedCircles f U) :
    Nonempty (TransverseCircles f U) := by
  refine ⟨⟨C.L,C.γ,C.emb,C.sep,C.locus,
    fun i _ _ h e => (h ((C.projected i).injective e)).elim,?_⟩⟩
  intro i j ne _ _ same W ow sw
  obtain ⟨g⟩ := H.germ lin C ne same
  obtain ⟨P⟩ := g.patch home op loc cf (C.projected i) (C.inside i)
  exact P.localize cf two (C.sep i j ne) (C.cap i) (C.cap j) U op (C.inside i) W ow sw

end
end WeakSakuma.Position
end
