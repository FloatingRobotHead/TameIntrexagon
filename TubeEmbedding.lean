module
public import ShrinkTube

/-!
# Embedding a sufficiently thin tube

Local injectivity and injectivity on the compact central circle give a
neighborhood on which the map is injective. A common contraction of
the transverse coordinates puts the entire closed tube inside it.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem embed_tube {X : Type} [TopologicalSpace X] [T2Space X]
    {j : T × I × I → X} (cj : Continuous j) (loc : IsLocallyInjective j)
    (inj : Injective fun s => j (s,halfLevel,halfLevel)) :
    ∃ r : I → I, IsEmbedding r ∧ r halfLevel = halfLevel ∧
      IsEmbedding fun p : T × I × I => j (p.1,r p.2.1,r p.2.2) := by
  let c : T → T × I × I := fun s => (s,halfLevel,halfLevel)
  have cc : Continuous c := continuous_id.prodMk continuous_const
  have core : InjOn j (range c) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ eq
    exact congrArg c (inj eq)
  obtain ⟨O,op,sub,io⟩ := core.exists_isOpen_superset (isCompact_range cc)
    (fun _ _ => cj.continuousAt) (by
      intro x _
      obtain ⟨U,ou,hu,iu⟩ := loc x
      exact ⟨U,ou.mem_nhds hu,iu⟩)
  obtain ⟨r,er,fix,small⟩ := shrink_tube op (fun s => sub ⟨s,rfl⟩)
  let f : T × I × I → T × I × I := fun p => (p.1,r p.2.1,r p.2.2)
  have cf : Continuous f := continuous_fst.prodMk
    ((er.continuous.comp continuous_snd.fst).prodMk (er.continuous.comp continuous_snd.snd))
  have inside (p) : f p ∈ O := small _ _ _
  have i : Injective (j ∘ f) := by
    intro p q e
    have eq := io (inside p) (inside q) e
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    exact Prod.ext fst (Prod.ext
      (er.injective (congrArg Prod.fst snd)) (er.injective (congrArg Prod.snd snd)))
  exact ⟨r,er,fix,((cj.comp cf).isClosedEmbedding i).isEmbedding⟩

end
end WeakSakuma
end
