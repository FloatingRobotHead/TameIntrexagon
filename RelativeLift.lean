module

public import LocalProjection

/-!
# Relative lifting of small perturbations

On a compact part of the source where the projection is a local
homeomorphism, the product of the projection with the identity has
an inverse on a neighborhood of the graph. This lets us lift a nearby
perturbation without choosing separate inverses on overlapping charts.
-/
@[expose] public section
namespace WeakSakuma.Perturb
open Set Topology Function
noncomputable section

variable {X E Y : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {K : Set X} {U : Set E} {p : E → Y}

theorem graph_chart (loc : IsLocalHomeomorphOn p U) (op : IsOpen U)
    (f : C(X,E)) (hk : IsCompact K) (ne : K.Nonempty) (inside : MapsTo f K U) :
    ∃ c : OpenPartialHomeomorph (X × Y) (X × E),
      (∀ x ∈ K, (x,p (f x)) ∈ c.source ∧ c (x,p (f x)) = (x,f x)) ∧
      ∀ z ∈ c.source, (c z).2 ∈ U ∧ p (c z).2 = z.2 := by
  let g : X → X × E := fun x => (x,f x)
  let q : X × E → X × Y := Prod.map id p
  have cl : IsLocalHomeomorphOn q (Prod.snd ⁻¹' U) := by
    intro z hz
    obtain ⟨c,src,eq⟩ := loc z.2 hz
    exact ⟨(OpenPartialHomeomorph.refl X).prod c,⟨mem_univ _,src⟩,
      congrArg (Prod.map (id : X → X)) eq⟩
  have dom : g '' K ⊆ Prod.snd ⁻¹' U := image_subset_iff.mpr inside
  have inj : InjOn q (g '' K) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    exact congrArg g (show x = y from congrArg Prod.fst h)
  have sk := hk.image (show Continuous g from continuous_id.prodMk f.continuous)
  obtain ⟨V,ov,hV,iV⟩ := inj.exists_isOpen_superset sk
    (fun _ h => cl.continuousAt (dom h)) (by
      intro z hz
      obtain ⟨c,hc,eq⟩ := cl _ (dom hz)
      exact ⟨c.source,c.open_source.mem_nhds hc,eq.symm ▸ c.injOn⟩)
  let S := V ∩ Prod.snd ⁻¹' U
  have os : IsOpen S := ov.inter (op.preimage continuous_snd)
  have sub : g '' K ⊆ S := subset_inter hV dom
  letI : Nonempty ↥S := (ne.image g |>.mono sub).to_subtype
  have localS : IsLocalHomeomorph (S.domRestrict q) := by
    intro x
    obtain ⟨a,ha,ea⟩ := os.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
    obtain ⟨b,hb,eb⟩ := cl x.val x.property.2
    refine ⟨a.trans b,⟨ha,?_⟩,?_⟩
    · change a x ∈ b.source
      rw [← ea]; exact hb
    change q ∘ Subtype.val = b ∘ a
    exact congrArg₂ Function.comp eb ea
  have emb : IsOpenEmbedding (S.domRestrict q) :=
    localS.isOpenEmbedding_of_injective fun x y h => Subtype.ext (iV x.property.1 y.property.1 h)
  let a := emb.toOpenPartialHomeomorph _
  let b := os.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : S → X × E)
  refine ⟨a.symm.trans b,?_,?_⟩
  · intro x hx
    let z : ↥S := ⟨g x,sub (mem_image_of_mem g hx)⟩
    have hz : z ∈ a.source := mem_univ _
    exact ⟨⟨a.map_source hz,mem_univ _⟩,congrArg b (a.left_inv hz)⟩
  intro z hz
  exact ⟨(a.symm z).property.2,congrArg Prod.snd (a.right_inv hz.1)⟩


variable [CompactSpace X]

/-- Lift any sufficiently close perturbation supported in K. Even
when K has empty interior, continuity along its frontier is automatic.
The lifted perturbation may be required to lie in any prescribed open
neighborhood for the compact-open topology. -/
theorem relative_lift (cp : Continuous p) (loc : IsLocalHomeomorphOn p U) (op : IsOpen U)
    (f : C(X,E)) (hk : IsCompact K) (inside : MapsTo f K U)
    {W : Set C(X,E)} (ow : IsOpen W) (hw : f ∈ W) :
    ∃ N : Set C(X,Y), IsOpen N ∧ (⟨p ∘ f,cp.comp f.continuous⟩ : C(X,Y)) ∈ N ∧
      ∀ g ∈ N, EqOn g (p ∘ f) Kᶜ → ∃ u ∈ W, p ∘ u = g ∧ EqOn u f Kᶜ ∧ MapsTo u K U := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ne
  · refine ⟨univ,isOpen_univ,mem_univ _,fun g _ eq => ⟨f,hw,?_,(fun _ _ => rfl),inside⟩⟩
    exact funext fun x => (eq (show x ∈ (∅ : Set X)ᶜ from by simp)).symm
  obtain ⟨c,branch,inv⟩ := graph_chart loc op f hk ne inside
  let g₀ : C(X,Y) := ⟨p ∘ f,cp.comp f.continuous⟩
  let v : C(X,Y) × X → X × Y := fun z => (z.2,z.1 z.2)
  have cv : Continuous v := continuous_snd.prodMk (continuous_fst.eval continuous_snd)
  have sub : {g₀} ×ˢ K ⊆ v ⁻¹' c.source := by
    rintro ⟨g,x⟩ ⟨h,hx⟩
    obtain rfl : g = g₀ := h
    exact (branch x hx).1
  obtain ⟨V,T,oV,_,v₀,kt,safe⟩ :=
    generalized_tube_lemma isCompact_singleton hk (c.open_source.preimage cv) sub
  let A := {g : C(X,Y) | g ∈ V ∧ EqOn g (p ∘ f) Kᶜ}
  let a₀ : ↥A := ⟨g₀,v₀ rfl,fun _ _ => rfl⟩
  let b : ↥A × X → X × Y := fun z => (z.2,z.1.val z.2)
  have cb : Continuous b := continuous_snd.prodMk (continuous_fst.subtype_val.eval continuous_snd)
  have ok (a : ↥A) (x : X) (h : x ∈ K) : b (a,x) ∈ c.source :=
    safe (show (a.val,x) ∈ V ×ˢ T from ⟨a.property.1,kt h⟩)
  let u (z : ↥A × X) := if z.2 ∈ K then (c (b z)).2 else f z.2
  have equal (a : ↥A) (x : X) (eq : a.val x = p (f x)) : u (a,x) = f x := by
    by_cases m : x ∈ K
    · change (if x ∈ K then (c (x,a.val x)).2 else f x) = _
      rw [if_pos m,eq,(branch x m).2]
    simp [u,m]
  have cu : Continuous u := by
    let M := (Prod.snd : ↥A × X → X) ⁻¹' K
    have closed : IsClosed M := hk.isClosed.preimage continuous_snd
    have pull : ContinuousOn u M := by
      have maps : MapsTo b M c.source := fun z h => ok z.1 z.2 h
      exact (c.continuousOn.comp cb.continuousOn maps).snd.congr
        (fun z hz => if_pos (show z.2 ∈ K from hz))
    have fix : ContinuousOn u (closure Mᶜ) := by
      apply (f.continuous.comp continuous_snd).continuousOn.congr
      intro z hz
      have cl : z.2 ∈ closure Kᶜ := by
        have t : closure Mᶜ ⊆ (Prod.snd : ↥A × X → X) ⁻¹' closure Kᶜ :=
          closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage continuous_snd)
        exact t hz
      exact equal z.1 z.2 (z.1.property.2.closure z.1.val.continuous
        (cp.comp f.continuous) cl)
    apply continuousOn_univ.mp
    apply (pull.union_of_isClosed fix closed isClosed_closure).mono
    intro z _
    exact (em (z ∈ M)).imp_right (fun h => subset_closure h)
  let J : C(↥A,C(X,E)) := (⟨u,cu⟩ : C(↥A × X,E)).curry
  have original : J a₀ = f := ContinuousMap.ext fun x => equal a₀ x rfl
  obtain ⟨N,oN,jN⟩ := isOpen_induced_iff.mp (ow.preimage J.continuous)
  have n₀ : a₀.val ∈ N := by
    change a₀ ∈ Subtype.val ⁻¹' N
    rw [jN,mem_preimage,original]
    exact hw
  refine ⟨V ∩ N,oV.inter oN,⟨a₀.property.1,n₀⟩,?_⟩
  intro g hg eq
  let a : ↥A := ⟨g,hg.1,eq⟩
  have ja : J a ∈ W := by
    change a ∈ J ⁻¹' W
    rw [← jN]
    exact hg.2
  have val (x : X) (m : x ∈ K) : J a x = (c (b (a,x))).2 := if_pos m
  refine ⟨J a,ja,?_,fun x hx => equal a x (eq hx),?_⟩
  · funext x
    change p (J a x) = g x
    by_cases m : x ∈ K
    · rw [val x m]
      exact (inv _ (ok a x m)).2
    rw [show J a x = f x from equal a x (eq m)]
    exact (eq m).symm
  intro x hx
  rw [val x hx]
  exact (inv _ (ok a x hx)).1


end
end WeakSakuma.Perturb
end
