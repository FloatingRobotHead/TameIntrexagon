module
public import RelativeLift
public import ShrinkTube

/-!
# Lifting a tube along its central circle

The chosen lift of the core specifies a branch of the inverse near
its graph. A uniform restriction in both transverse directions puts
the full parameter box inside the domain of that branch.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {U : Set X} {q : X → Y} {f : T → X} {k : T × I × I → Y}

theorem lift_tube_inside (loc : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (cf : Continuous f) (inside : ∀ s, f s ∈ U) (ck : Continuous k)
    (eq : ∀ s, k (s,halfLevel,halfLevel) = q (f s)) :
    ∃ (r : I → I) (j : T × I × I → X), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      Continuous j ∧ (∀ z, j z ∈ U) ∧ (∀ s, j (s,halfLevel,halfLevel) = f s) ∧
      ∀ s u v, q (j (s,u,v)) = k (s,r u,r v) := by
  obtain ⟨c,core,inv⟩ := Perturb.graph_chart loc op ⟨f,cf⟩ isCompact_univ
    univ_nonempty (fun s _ => inside s)
  let g (z : T × I × I) := (z.1,k z)
  have cg : Continuous g := continuous_fst.prodMk ck
  have near (s) : (s,halfLevel,halfLevel) ∈ g ⁻¹' c.source := by
    change (s,k (s,halfLevel,halfLevel)) ∈ c.source
    rw [eq]
    exact (core s (mem_univ _)).1
  obtain ⟨r,er,fix,good⟩ := shrink_tube (c.open_source.preimage cg) near
  let d (z : T × I × I) := (z.1,r z.2.1,r z.2.2)
  have cd : Continuous d := continuous_fst.prodMk
    ((er.continuous.comp continuous_snd.fst).prodMk (er.continuous.comp continuous_snd.snd))
  have dom (z) : g (d z) ∈ c.source := good z.1 z.2.1 z.2.2
  let j (z) := (c (g (d z))).2
  have cj : Continuous j := (c.continuousOn.comp_continuous (cg.comp cd) dom).snd
  refine ⟨r,j,er,fix,cj,fun z => (inv _ (dom z)).1,?_,fun s u v => (inv _ (dom (s,u,v))).2⟩
  intro s
  change (c (s,k (s,r halfLevel,r halfLevel))).2 = f s
  rw [fix,eq]
  exact congrArg Prod.snd (core s (mem_univ _)).2

theorem lift_tube (loc : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (cf : Continuous f) (inside : ∀ s, f s ∈ U) (ck : Continuous k)
    (eq : ∀ s, k (s,halfLevel,halfLevel) = q (f s)) :
    ∃ (r : I → I) (j : T × I × I → X), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      Continuous j ∧ (∀ s, j (s,halfLevel,halfLevel) = f s) ∧
      ∀ s u v, q (j (s,u,v)) = k (s,r u,r v) := by
  obtain ⟨r,j,er,fix,cj,_,core,proj⟩ := lift_tube_inside loc op cf inside ck eq
  exact ⟨r,j,er,fix,cj,core,proj⟩

end
end WeakSakuma
end
