module

public import StrongAnchorPatchDef

@[expose] public section

/-!
# Saturated support for a correction on one common section

A marked base determines its listed plane uniquely. We first exclude
the compact sets of bases on the other planes. The enlarged interval
has no boundary point on the plane section. Membership in it is
therefore constant on each connected component of the section.
-/
namespace Tame.Ray.Box
open Set Topology Split Lift Model Metric
noncomputable section
variable {K : Knot} {D : ConeTest K} {P I : Set Space}

theorem Marked.unique_plane (h : Marked D) {Q : Set Space}
    (hp : P ∈ Support.planes K) (hq : Q ∈ Support.planes K)
    {v : FourPoints} (hv : v ∈ D.B) (pv : v ∈ InPlane P) (qv : v ∈ InPlane Q) : P = Q := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hv
  exact unique_carrier (h.reg.good _ hz) (h.one _ hz) hp hq pv qv

private theorem plane_neighborhood (h : Marked D) (hp : P ∈ Support.planes K) :
    ∃ N : Set FourPoints, IsOpen N ∧ InPlane P ⊆ N ∧
      ∀ v ∈ D.B ∩ N, v ∈ InSection K P := by
  obtain ⟨f,lc,_,att,_⟩ := h.reg.lab
  let A := Prod.fst '' D.S
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (D.compact.image continuous_fst)
  let π : A → FourPoints := fun x => vertices K D.w x.val
  have cont : Continuous π := (vertices_continuous K D.w).comp continuous_subtype_val
  let C := π '' (f ⁻¹' {P})ᶜ
  have closed : IsClosed C := ((lc {P}).isClosed_compl.isCompact.image cont).isClosed
  refine ⟨Cᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro _ hv ⟨x,out,rfl⟩
    obtain ⟨z,hz,ex⟩ := x.property
    apply out
    change f x = P
    have good : GoodRear K D.hw D.hs x.val := ex ▸ h.reg.good _ hz
    have one : CollinearFrame K D.hw D.hs x.val → AtMostOne K (vertices K D.w x.val) :=
      ex ▸ h.one _ hz
    exact attached_eq_of_grid good one (att x) hp hv
  rintro _ ⟨⟨x,hx,rfl⟩,out⟩
  let q : A := ⟨x,hx⟩
  have eq : f q = P := by_contra fun ne => out ⟨q,ne,rfl⟩
  rw [← eq]
  exact fun j => ⟨vertices_mem _ _ _ _,(att q).onFrame j⟩

private theorem product_shrink (compact : IsCompact I)
    {U : Set FourPoints} (op : IsOpen U) (inc : ∀ v : FourPoints, (∀ j, v j ∈ I) → v ∈ U) :
    ∃ S : Set Space, IsOpen S ∧ I ⊆ S ∧ IsCompact (closure S) ∧
      ∀ v : FourPoints, (∀ j, v j ∈ closure S) → v ∈ U := by
  have c : IsCompact {v : FourPoints | ∀ j, v j ∈ I} := isCompact_pi_infinite fun _ => compact
  obtain ⟨δ,pos,small⟩ := c.exists_thickening_subset_open op (fun _ h => inc _ h)
  obtain ⟨B,cB,nB,bsub⟩ := exists_compact_between compact isOpen_thickening
    (self_subset_thickening pos I)
  have inside := closure_minimal (interior_subset (s := B)) cB.isClosed
  refine ⟨interior B,isOpen_interior,nB,cB.of_isClosed_subset isClosed_closure inside,?_⟩
  intro v hv
  choose y hy close using fun j => mem_thickening_iff.mp (bsub (inside (hv j)))
  exact small (mem_thickening_iff.mpr ⟨y,hy,(dist_pi_lt_iff pos).mpr close⟩)

private theorem cuts_constant {V : Set Space} (op : IsOpen V)
    (bd : ∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P)
    {C : Set FourPoints} (sub : C ⊆ InSection K P) (conn : IsConnected C)
    {v : FourPoints} (hc : v ∈ C) (mem : ∀ j, v j ∈ V) :
    ∀ w ∈ C, ∀ j, w j ∈ V := by
  intro w hw j
  let Y := (fun v : FourPoints => v j) '' C
  have pc : IsPreconnected Y := conn.2.image _ (continuous_apply j).continuousOn
  by_contra bad
  have cover : Y ⊆ closure V ∪ Vᶜ := fun y _ =>
    (em (y ∈ V)).imp_left fun hy => subset_closure hy
  obtain ⟨y,⟨x,hx,rfl⟩,cl,out⟩ := isPreconnected_closed_iff.mp pc _ _ isClosed_closure
    op.isClosed_compl cover ⟨v j,mem_image_of_mem _ hc,subset_closure (mem j)⟩
      ⟨w j,mem_image_of_mem _ hw,bad⟩
  exact bd _ cl (sub hx j).1 out (sub hx j).2

theorem Marked.patch (h : Marked D) (hp : P ∈ Support.planes K) (hi : SectionInterval K P I)
    {U : Set FourPoints} (op : IsOpen U)
    (inc : ∀ v : FourPoints, (∀ j, v j ∈ I) → v ∈ U) :
    ∃ S : Set Space, IsOpen S ∧ I ⊆ S ∧ ∀ V : Set Space, IsOpen V → I ⊆ V → V ⊆ S →
      (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) →
        ∃ Z α, AnchorPatch D P I V U Z α := by
  obtain ⟨N,oN,pn,plane⟩ := plane_neighborhood h hp
  have cI : IsCompact I := by
    obtain ⟨t,_,lift,_,_⟩ := (show SectionInterval K P I from hi)
    exact (knot_compact K).of_isClosed_subset (hi.isClosed (listed_closed hp))
      (by rw [lift]; exact image_subset_range _ _)
  obtain ⟨S,os,si,cs,small⟩ := product_shrink cI (op.inter oN)
    (fun v hv => ⟨inc v hv,pn (fun j => hi.on_plane (hv j))⟩)
  refine ⟨S,os,si,?_⟩
  intro V ov iv vs bd
  let T : Set FourPoints := {v | ∀ j, v j ∈ closure V}
  have ct : IsCompact T :=
    isCompact_pi_infinite fun _ => cs.of_isClosed_subset isClosed_closure (closure_mono vs)
  let B := (range K.curve ∩ P) \ V
  have closed : IsClosed B := ((knot_compact K).isClosed.inter (listed_closed hp)).sdiff ov
  let R := (⋃ j : Fin 4, (fun v : FourPoints => v j) ⁻¹' B)ᶜ
  have oR : IsOpen R :=
    (isClosed_iUnion_of_finite fun j => closed.preimage (continuous_apply j)).isOpen_compl
  have sub : T ⊆ (U ∩ N) ∩ R := by
    intro v hv
    refine ⟨small v (fun j => closure_mono vs (hv j)),?_⟩
    intro bad
    obtain ⟨j,⟨hy,hp'⟩,out⟩ := mem_iUnion.mp bad
    exact bd _ (hv j) hy out hp'
  obtain ⟨Z,cZ,tZ,zsub⟩ := exists_compact_between ct ((op.inter oN).inter oR) sub
  obtain ⟨α,zα,oα,unit⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := Z)).isClosed_compl ct.isClosed
    (disjoint_left.mpr fun _ out ht => out (tZ ht))
  have inside (v : FourPoints) (mem : ∀ j, v j ∈ V) : v ∈ interior Z ∧ α v = 1 := by
    have tv : v ∈ T := fun j => subset_closure (mem j)
    exact ⟨tZ tv,oα tv⟩
  have clear (v) (hz : v ∈ Z) (j) (rng : v j ∈ range K.curve) (out : v j ∉ V) (pl : v j ∈ P) :
      False := (zsub hz).2 (mem_iUnion.mpr ⟨j,⟨rng,pl⟩,out⟩)
  have on {v} (hv : v ∈ D.B ∩ Z) : v ∈ InSection K P :=
    plane v ⟨hv.1,(zsub hv.2).1.2⟩
  have good {v} (hv : v ∈ D.B ∩ Z) (j) : v j ∈ V :=
    by_contra fun out => clear v hv.2 j (on hv j).1 out (on hv j).2
  refine ⟨Z,α,cZ,fun _ hz => (zsub hz).1.1,α.continuous,unit,
    fun _ out => zα (fun hi => out (interior_subset hi)),inside,clear,?_,?_,?_⟩
  · exact fun v hv => (inside _ (fun j => iv (labelFrames_common.mp hv.2 j))).1
  · exact Subset.antisymm (fun v hv => ⟨hv.1,(inside v (good hv)).1⟩)
      (fun _ hv => ⟨hv.1,interior_subset hv.2⟩)
  rintro Q hQ C sub conn ⟨v,hc,hv⟩
  have eq := h.unique_plane hQ hp hv.1 (fun j => (sub hc j).2) (fun j => (on hv j).2)
  subst Q
  exact disjoint_left.mpr fun w hw h' => h'.2 <|
    interior_subset (inside w (cuts_constant ov bd sub conn hc (good hv) w hw)).1

end
end Tame.Ray.Box
