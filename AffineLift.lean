module
public import FlatAxes

/-!
# Lifting one common affine contraction of a tube

The inverse branch over the graph defines a candidate lift on a neighborhood
of the central circle. Its image there is locally injective at each point of
the circle. Compactness gives an injectivity neighborhood for the whole
circle before contracting both transverse parameters once.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

theorem shrink_affine {O : Set (T × I × I)} (op : IsOpen O)
    (inO : ∀ s, (s,halfLevel,halfLevel) ∈ O) :
    ∃ r : I → I, IsEmbedding r ∧ AffineLevel r ∧ r halfLevel = halfLevel ∧
      ∀ s u v, (s,r u,r v) ∈ O := by
  have core : (univ : Set T) ×ˢ {(halfLevel,halfLevel)} ⊆ O := by
    rintro ⟨s,p⟩ ⟨_,hp⟩
    change p = (halfLevel,halfLevel) at hp
    subst p
    exact inO s
  obtain ⟨A,B,_,oB,full,center,inc⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton op core
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (oB.mem_nhds (center rfl))
  let c := min ε 1
  have cp : 0 < c := lt_min pos zero_lt_one
  have c1 : c ≤ 1 := min_le_right _ _
  have ce : c ≤ ε := min_le_left _ _
  have bounds (t : I) : -(c/2) ≤ c * (t.val - 1/2) ∧ c * (t.val - 1/2) ≤ c/2 := by
    have low := mul_nonneg cp.le t.property.1
    have high := mul_le_mul_of_nonneg_left t.property.2 cp.le
    constructor <;> linarith
  let r : I → I := fun t => ⟨1/2 + c * (t.val - 1/2),by
    obtain ⟨lo,hi⟩ := bounds t
    constructor <;> linarith⟩
  have cr : Continuous r := (continuous_const.add
    (continuous_const.mul (continuous_subtype_val.sub continuous_const))).subtype_mk _
  have ir : Injective r := by
    intro s t e
    have eq : 1/2 + c * (s.val - 1/2) = 1/2 + c * (t.val - 1/2) := congrArg Subtype.val e
    exact Subtype.ext (sub_left_inj.mp (mul_left_cancel₀ cp.ne' (add_left_cancel eq)))
  have close (t : I) : dist (r t) halfLevel < ε := by
    rw [Subtype.dist_eq,Real.dist_eq]
    change |1/2 + c * (t.val - 1/2) - 1/2| < ε
    obtain ⟨lo,hi⟩ := bounds t
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨r,(cr.isClosedEmbedding ir).isEmbedding,?_,?_,?_⟩
  · exact ⟨1/2-c/2,c,fun t => by simp only [r]; ring⟩
  · apply Subtype.ext
    simp [r,halfLevel]
  intro s u v
  apply inc
  refine ⟨full (mem_univ s),sub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (close u) (close v)

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

theorem ProjectedGerm.affine_lift (G : ProjectedGerm q f γ η)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U) :
    ∃ (r : I → I) (j : T × I × I → X), IsEmbedding r ∧ AffineLevel r ∧
      r halfLevel = halfLevel ∧ IsEmbedding j ∧ (∀ s, j (s,halfLevel,halfLevel) = f (γ s)) ∧
      ∀ s u v, q (j (s,u,v)) = G.k (s,r u,r v) := by
  obtain ⟨c,core,inv⟩ := Perturb.graph_chart home op ⟨f ∘ γ,emb.continuous⟩
    isCompact_univ univ_nonempty (fun s _ => sub (mem_range_self s))
  let g (z : T × I × I) := (z.1,G.k z)
  let h (z : T × I × I) := (c (g z)).2
  let a (s : T) := (s,halfLevel,halfLevel)
  have ca : Continuous a := continuous_id.prodMk continuous_const
  have cg : Continuous g := continuous_fst.prodMk G.ck
  let O := g ⁻¹' c.source
  have oO : IsOpen O := c.open_source.preimage cg
  have mid (s) : g (a s) = (s,q (f (γ s))) := by simp only [g,a,G.hor,G.start]
  have near (s) : a s ∈ O := by
    change g (a s) ∈ c.source
    rw [mid]
    exact (core s (mem_univ _)).1
  have hm (s) : h (a s) = f (γ s) := by
    change (c (g (a s))).2 = _
    rw [mid]
    exact congrArg Prod.snd (core s (mem_univ _)).2
  have hc : ContinuousOn h O := (c.continuousOn.comp cg.continuousOn (fun _ hz => hz)).snd
  have proj (z) (hz : z ∈ O) : q (h z) = G.k z := (inv _ hz).2
  have inj : InjOn h (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [hm,hm] at e
    exact congrArg a (emb.injective e)
  obtain ⟨V,ov,sv,iv⟩ := inj.exists_isOpen_superset (isCompact_range ca)
    (by rintro _ ⟨s,rfl⟩; exact hc.continuousAt (oO.mem_nhds (near s)))
    (by
      rintro _ ⟨s,rfl⟩
      obtain ⟨B,n,b⟩ := G.loc s
      refine ⟨O ∩ B,Filter.inter_mem (oO.mem_nhds (near s)) n,?_⟩
      intro x hx y hy e
      apply b hx.2 hy.2
      rw [← proj x hx.1,← proj y hy.1,e])
  obtain ⟨r,er,ar,fix,small⟩ :=
    shrink_affine (oO.inter ov) (fun s => ⟨near s,sv (mem_range_self s)⟩)
  let R : T × I × I → T × I × I := Prod.map id (Prod.map r r)
  have eR : IsEmbedding R := IsEmbedding.id.prodMap (er.prodMap er)
  have mem (z) : R z ∈ O ∩ V := small z.1 z.2.1 z.2.2
  have cj : Continuous (h ∘ R) := hc.comp_continuous eR.continuous (fun z => (mem z).1)
  have ij : Injective (h ∘ R) := fun x y e => eR.injective (iv (mem x).2 (mem y).2 e)
  refine ⟨r,h ∘ R,er,ar,fix,(cj.isClosedEmbedding ij).isEmbedding,?_,fun s u v => ?_⟩
  · intro s
    change h (s,r halfLevel,r halfLevel) = _
    rw [fix]
    exact hm s
  · exact proj _ (mem (s,u,v)).1

end
end WeakSakuma
end
