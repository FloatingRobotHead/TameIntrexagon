module

public import AffineLift
public import PatchLocal

/-!
# Affine transverse coordinates through the local construction

The annular reparametrization used for the cap may be nonlinear.
The restriction used for each annulus itself is affine, with either
orientation. This preserves the plane covers of both joining strips.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

theorem ProjectedGerm.flat_patch (G : ProjectedGerm q f γ η) (flat : FlatAxes G.k)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U) :
    ∃ P : CrossingPatch f γ η, FlatAxes (q ∘ P.j) := by
  obtain ⟨w,J,ew,aw,wh,ej,mid,proj⟩ := G.affine_lift home op emb sub
  have cw := ew.continuous
  let A := G.A ∘ Prod.map (id : T → T) w
  let B := G.B ∘ Prod.map (id : T → T) w
  have ca : Continuous A := G.ca.comp (continuous_id.prodMap cw)
  have cb : Continuous B := G.cb.comp (continuous_id.prodMap cw)
  have start (s) : A (s,halfLevel) = γ s := by
    change G.A (s,w halfLevel) = γ s
    rw [wh,G.start]
  have other (s) : B (s,halfLevel) = G.B (s,halfLevel) := by
    change G.B (s,w halfLevel) = _
    rw [wh]
  have hor (s u) : J (s,u,halfLevel) = f (A (s,u)) := by
    have eqn : q ∘ (fun t => J (s,t,halfLevel)) = q ∘ (fun t => f (A (s,t))) := by
      funext t
      simp only [comp_apply,proj,wh,G.hor]
      rfl
    exact congrFun ((T2Space.isSeparatedMap q).eq_of_comp_eq loc
      (ej.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (cf.comp (ca.comp (continuous_const.prodMk continuous_id))) eqn halfLevel
      (by change J (s,halfLevel,halfLevel) = f (A (s,halfLevel)); rw [mid,start])) u
  have vert (s v) : J (s,halfLevel,v) = f (B (s,v)) := by
    have eqn : q ∘ (fun t => J (s,halfLevel,t)) = q ∘ (fun t => f (B (s,t))) := by
      funext t
      simp only [comp_apply,proj,wh,G.vert]
      rfl
    exact congrFun ((T2Space.isSeparatedMap q).eq_of_comp_eq loc
      (ej.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (cf.comp (cb.comp (continuous_const.prodMk continuous_id))) eqn halfLevel
      (by change J (s,halfLevel,halfLevel) = f (B (s,halfLevel)); rw [mid,other,G.seam])) v
  refine ⟨⟨A,B,?_,?_,congrArg range (funext start),
    (congrArg range (funext other)).trans G.other,J,ej,hor,vert⟩,?_⟩
  · apply (ca.isClosedEmbedding ?_).isEmbedding
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have d := ej.injective ((hor s u).trans ((congrArg f h).trans (hor t v).symm))
    exact congrArg (fun p : T × I × I => (p.1,p.2.1)) d
  · apply (cb.isClosedEmbedding ?_).isEmbedding
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have d := ej.injective ((vert s u).trans ((congrArg f h).trans (vert t v).symm))
    exact congrArg (fun p : T × I × I => (p.1,p.2.2)) d

  · have e : q ∘ J = fun p : T × I × I => G.k (p.1,w p.2.1,w p.2.2) :=
      funext fun p => proj p.1 p.2.1 p.2.2
    change FlatAxes (q ∘ J)
    rw [e]
    exact flat.restrict aw aw

open ThinBand in
private theorem thin_affine {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s) :
    ∃ (B : OneBand γ) (r : I → I), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      AffineLevel r ∧ (∀ s t, B.band (s,t) = b (s,r t)) := by
  obtain ⟨d,ed,bd⟩ := cap
  have seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary) := by
    rw [show d ∘ diskBoundary = γ from funext bd,center]
  rcases band_side eb ed.isEmbedding seam with left|right
  · obtain ⟨B,h⟩ := ThinBand.directed eb center ed.isEmbedding bd left
    exact ⟨B,mid,mid_emb,mid_center,⟨1/4,1/2,fun t => by simp only [mid]; ring⟩,h⟩
  let a : T × I → StandardDisk := b ∘ Prod.map id unitInterval.symm
  have flip : IsEmbedding unitInterval.symm := unitInterval.symmHomeomorph.isEmbedding
  have ea : IsEmbedding a := eb.comp (IsEmbedding.id.prodMap flip)
  have fix : unitInterval.symm halfLevel = halfLevel := by
    ext
    norm_num [unitInterval.coe_symm_eq,halfLevel]
  have ca : range (fun s => a (s,halfLevel)) = range γ := by
    change range (fun s => b (s,unitInterval.symm halfLevel)) = _
    rw [fix,center]
  have off (s : T) (t : I) (h : t < halfLevel) : a (s,t) ∉ range d := by
    have lt := unitInterval.strictAnti_symm h
    rw [fix] at lt
    exact right _ _ lt
  obtain ⟨B,h⟩ := ThinBand.directed ea ca ed.isEmbedding bd off
  refine ⟨B,unitInterval.symm ∘ mid,flip.comp mid_emb,?_,?_,h⟩
  · rw [comp_apply,mid_center,fix]
  exact ⟨3/4,-1/2,fun t => by simp only [comp_apply,unitInterval.coe_symm_eq,mid]; ring⟩

namespace CrossingPatch
private theorem thin_axis {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    {r : I → I} (er : IsEmbedding r) (fix : r halfLevel = halfLevel) :
    ∃ (B : OneBand γ) (p : I → I), IsEmbedding p ∧ AffineLevel p ∧ p halfLevel = halfLevel ∧
      ∀ s t, B.band (s,t) = b (s,r (p t)) := by
  have e : IsEmbedding (b ∘ Prod.map id r) := eb.comp (IsEmbedding.id.prodMap er)
  have c : range (fun s => (b ∘ Prod.map id r) (s,halfLevel)) = range γ := by
    change range (fun s => b (s,r halfLevel)) = _
    rw [fix,center]
  obtain ⟨B,p,ep,hp,ap,eq⟩ := thin_affine e c cap
  exact ⟨B,p,ep,ap,hp,eq⟩

private theorem localize_flat {π : X → R3} (P : CrossingPatch f γ η) (flat : FlatAxes (π ∘ P.j)) (c : Continuous f) (two : AtMostTwo f)
    (sep : Disjoint (range γ) (range η))
    (capγ : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    (capη : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = η s)
    (U : Set X) (opU : IsOpen U) (subU : range (f ∘ γ) ⊆ U)
    (W : Set X) (opW : IsOpen W) (subW : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W ∧ FlatAxes (π ∘ g.chart) := by
  obtain ⟨V,opV,subV,axes⟩ := P.avoid c two sep
  let O := P.j ⁻¹' (V ∩ U ∩ W)
  have op : IsOpen O := ((opV.inter opU).inter opW).preimage P.ej.continuous
  have center (s) : (s,halfLevel,halfLevel) ∈ O := by
    have m : P.j (s,halfLevel,halfLevel) ∈ range (f ∘ γ) := by
      rw [P.hor,range_comp,← P.centerA]
      exact mem_image_of_mem f (mem_range_self s)
    exact ⟨⟨subV m,subU m⟩,subW m⟩
  obtain ⟨r,er,ar,fix,small⟩ := shrink_affine op center
  obtain ⟨L,p,ep,ap,hp,l⟩ := thin_axis P.ea P.centerA capγ er fix
  obtain ⟨R,q,eq,aq,hq,k⟩ := thin_axis P.eb P.centerB capη er fix
  let j := P.j ∘ Prod.map id (Prod.map (r ∘ p) (r ∘ q))
  have ej : IsEmbedding j := P.ej.comp
    (IsEmbedding.id.prodMap ((er.comp ep).prodMap (er.comp eq)))
  have hor (s u) : j (s,u,halfLevel) = f (L.band (s,u)) := by
    change P.j (s,r (p u),r (q halfLevel)) = _
    rw [hq,fix,P.hor,l]
  have vert (s v) : j (s,halfLevel,v) = f (R.band (s,v)) := by
    change P.j (s,r (p halfLevel),r (q v)) = _
    rw [hp,fix,P.vert,k]
  have loc (s u v) : j (s,u,v) ∈ V ∩ U ∩ W := small s (p u) (q v)
  have axis (s u v) (h : j (s,u,v) ∈ range f) : u = halfLevel ∨ v = halfLevel := by
    rcases axes s (r (p u)) (r (q v)) (loc s u v).1.1 h with x|y
    · exact Or.inl (ep.injective (er.injective (by rw [x,hp,fix])))
    exact Or.inr (eq.injective (er.injective (by rw [y,hq,fix])))
  refine ⟨⟨L,R,j,ej,hor,vert,fun s u v _ _ _ _ => axis s u v,?_⟩,?_,flat.restrict (ar.comp ap) (ar.comp aq)⟩
  · rintro _ ⟨⟨s,u,v⟩,rfl⟩
    exact (loc s u v).1.2
  rintro _ ⟨⟨s,u,v⟩,rfl⟩
  exact (loc s u v).2

end CrossingPatch

theorem ProjectedGerm.flat_local (G : ProjectedGerm q f γ η) (flat : FlatAxes G.k)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U)
    (two : AtMostTwo f) (sep : Disjoint (range γ) (range η))
    (capγ : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    (capη : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = η s)
    (W : Set X) (ow : IsOpen W) (sw : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W ∧
      ∀ b : Bool, FlatCover (range (fun p : T × I =>
        q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  obtain ⟨P,fp⟩ := G.flat_patch flat home op loc cf emb sub
  obtain ⟨g,r,h⟩ := P.localize_flat fp cf two sep capγ capη U op sub W ow sw
  exact ⟨g,r,FlatAxes.strips g h⟩

end
end WeakSakuma
end
