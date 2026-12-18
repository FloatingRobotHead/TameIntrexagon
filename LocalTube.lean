module
public import ShrinkTube

/-!
# Local injectivity on a smaller tube

The locus where a map is injective on a neighborhood is open.
Shrink both transverse coordinates into that locus and pull its
injectivity neighborhoods back along the contraction.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem loc_tube {Y : Type} {k : T × I × I → Y}
    (loc : ∀ s, ∃ V ∈ 𝓝 (s,halfLevel,halfLevel), Set.InjOn k V) :
    ∃ r : I → I, IsEmbedding r ∧ r halfLevel = halfLevel ∧
      IsLocallyInjective fun p : T × I × I => k (p.1,r p.2.1,r p.2.2) := by
  let O := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn k V}
  have op : IsOpen O := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V,o,h,i⟩
    exact ⟨V,fun _ m => ⟨V,o,m,i⟩,o,h⟩
  have central (s) : (s,halfLevel,halfLevel) ∈ O := by
    obtain ⟨V,hV,inj⟩ := loc s
    obtain ⟨U,sub,o,h⟩ := mem_nhds_iff.mp hV
    exact ⟨U,o,h,inj.mono sub⟩
  obtain ⟨r,er,mid,into⟩ := shrink_tube op central
  let f := fun p : T × I × I => (p.1,r p.2.1,r p.2.2)
  have cf : Continuous f := continuous_fst.prodMk
    ((er.continuous.comp continuous_snd.fst).prodMk (er.continuous.comp continuous_snd.snd))
  have fi : Injective f := by
    intro p q eq
    have a := congrArg Prod.fst eq
    have bc := congrArg Prod.snd eq
    have b := congrArg Prod.fst bc
    have c := congrArg Prod.snd bc
    exact Prod.ext a (Prod.ext (er.injective b) (er.injective c))
  refine ⟨r,er,mid,?_⟩
  intro p
  obtain ⟨V,o,h,i⟩ := into p.1 p.2.1 p.2.2
  exact ⟨f ⁻¹' V,o.preimage cf,h,fun _ x _ y eq => fi (i x y eq)⟩

end
end WeakSakuma
end
