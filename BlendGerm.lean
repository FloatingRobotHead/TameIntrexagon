module
public import BlendField
public import FlatLocal
public import FieldExist
public import FieldGerm

/-!
# Projected crossing germs with finite-plane joining strips
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower Filter
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X] {K : Tower.Complex V}
  {U : Set X} {q : X → R3} {f : StandardDisk → X} {v : V → R3}
  {e : StandardDisk ≃ₜ ↥K.points} {W : Set V} {u : Orientation V}
  {D : Decomposition K v W (doubleCoords e f)} {G : Coords V → Coords V}

omit [T2Space X] in
theorem Decomposition.Field.flat_germ (h : D.Field u G) (inj : u.Coherent K)
    (lin : ∀ z, q (f z) = affine v (e z))
    (C : CappedCircles f U) {i j : C.L} (ne : i ≠ j)
    (same : range (f ∘ C.γ i) = range (f ∘ C.γ j)) :
    ∃ g : ProjectedGerm q f (C.γ i) (C.γ j), FlatAxes g.k := by
  classical
  obtain ⟨L,cL,zero,paste⟩ := paste_blend D.a D.b D.cover D.ne D.meet G
  have law : D.Blended G L := paste
  obtain ⟨δ,small,near⟩ := ((h.shift law).and (blend_local D.a D.b D.cover D.meet
    (fun x => combine v x.1) (fun x => combine v (G x).1) (fun x => combine v (G x).2)
    (h.mixed inj) (h.turn inj))).exists
  have local' := near (clippedTube v δ L) (law.form δ)
  obtain ⟨η,cη,other,dis,agree⟩ := C.mate ne same
  let r := signedLevel
  have cr : Continuous r := continuous_subtype_val.sub continuous_const
  have ir : Injective r := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have rh : r halfLevel = 0 := sub_self _
  let x (s) := pairCoords e (C.γ i s,η s)
  have cx : Continuous x := (e.continuous.comp (C.emb i).continuous).subtype_val.prodMk
    (e.continuous.comp cη).subtype_val
  have ix : Injective x := fun s t h =>
    (C.emb i).injective (e.injective (Subtype.ext (congrArg Prod.fst h)))
  have mem (s) : x s ∈ doubleCoords e f := ⟨(C.γ i s,η s),⟨dis s,(agree s).symm⟩,rfl⟩
  have cg : Continuous (L ∘ Prod.map x r) :=
    cL.comp_continuous (cx.prodMap cr) (fun p => ⟨mem p.1,signedLevel_mem p.2⟩)
  let A (p : T × I) : ↥K.points :=
    ⟨(x p.1).1 + δ • (L (x p.1,r p.2)).1,(small _ (mem p.1) _ (signedLevel_mem p.2)).1⟩
  let B (p : T × I) : ↥K.points :=
    ⟨(x p.1).2 + δ • (L (x p.1,r p.2)).2,(small _ (mem p.1) _ (signedLevel_mem p.2)).2⟩
  have ca : Continuous A := by
    unfold A
    apply Continuous.subtype_mk
    have hh := (cx.fst.comp (continuous_fst (X := T) (Y := I))).add (cg.fst.const_smul δ)
    convert hh using 1
    funext p
    rfl
  have cb : Continuous B := by
    unfold B
    apply Continuous.subtype_mk
    have hh := (cx.snd.comp (continuous_fst (X := T) (Y := I))).add (cg.snd.const_smul δ)
    convert hh using 1
    funext p
    rfl
  have left (s) : (e.symm ∘ A) (s,halfLevel) = C.γ i s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [A,rh,zero _ (mem s),Prod.fst_zero,smul_zero,add_zero]; rfl)
  have right (s) : (e.symm ∘ B) (s,halfLevel) = η s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [B,rh,zero _ (mem s),Prod.snd_zero,smul_zero,add_zero]; rfl)
  let w := Prod.map x (Prod.map r r)
  have cw : Continuous w := cx.prodMap (cr.prodMap cr)
  have iw : Injective w := ix.prodMap (ir.prodMap ir)
  have cv : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have ck : Continuous (clippedTube v δ L ∘ w) := by
    have c₁ : Continuous (fun p : T × I × I => combine v (x p.1).1) := cv.comp (cx.fst.comp continuous_fst)
    have c₂ := (cv.comp (cg.fst.comp (show Continuous (fun p : T × I × I => (p.1,p.2.1)) from continuous_fst.prodMk continuous_snd.fst))).const_smul δ
    have c₃ := (cv.comp (cg.snd.comp (show Continuous (fun p : T × I × I => (p.1,p.2.2)) from continuous_fst.prodMk continuous_snd.snd))).const_smul δ
    convert (c₁.add c₂).add c₃ using 1
    funext p
    rfl
  have cz : combine v (0 : V → ℝ) = 0 := by simp [combine]
  refine ⟨⟨e.symm ∘ A,e.symm ∘ B,e.symm.continuous.comp ca,e.symm.continuous.comp cb,
    left,(congrArg range (funext right)).trans other,fun s => (congrArg f (right s)).trans (agree s),
    clippedTube v δ L ∘ w,ck,?_,?_,?_⟩,law.flat_axes δ x mem⟩
  · intro s t
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r t)).1 + δ •
      combine v (L (x s,r halfLevel)).2 = combine v ((x s).1 + δ • (L (x s,r t)).1)
    rw [rh,zero _ (mem s),Prod.snd_zero,cz,smul_zero,add_zero,motion_combine]
  · intro s t
    have eq : combine v (x s).1 = combine v (x s).2 :=
      (lin (C.γ i s)).symm.trans ((congrArg q (agree s).symm).trans (lin (η s)))
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r halfLevel)).1 + δ •
      combine v (L (x s,r t)).2 = combine v ((x s).2 + δ • (L (x s,r t)).2)
    rw [rh,zero _ (mem s),Prod.fst_zero,cz,smul_zero,add_zero,eq,motion_combine]
  intro s
  obtain ⟨O,ho,inj⟩ := local' _ (mem s)
  have hh : w (s,halfLevel,halfLevel) = (x s,0,0) := by
    change (x s,r halfLevel,r halfLevel) = _
    rw [rh]
  rw [← hh] at ho
  refine ⟨w ⁻¹' O,cw.continuousAt.preimage_mem_nhds ho,?_⟩
  exact fun a ha b hb h => iw (inj (show w a ∈ _ from ⟨ha,mem a.1⟩)
    (show w b ∈ _ from ⟨hb,mem b.1⟩) h)

theorem Decomposition.Field.flat_crossings (h : D.Field u G) (inj : u.Coherent K)
    (lin : ∀ z, q (f z) = affine v (e z))
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (two : AtMostTwo f) (C : CappedCircles f U) :
    FlatCrossings C q := by
  intro i j ne same Y oy sy
  obtain ⟨g,flat⟩ := h.flat_germ inj lin C ne same
  exact g.flat_local flat home op loc cf (C.projected i) (C.inside i) two
    (C.sep i j ne) (C.cap i) (C.cap j) Y oy sy

end
end WeakSakuma.Position
end
