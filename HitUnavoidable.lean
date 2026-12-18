module

public import HitTargets
public import Mathlib.Topology.TietzeExtension
public import Tame.Continuation

@[expose] public section

/-! A sign field on a compact spatial set can encode any clopen
two-way assignment. If each such field meets its assigned target,
one connected component meets both closed targets. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section

theorem common_hit_component {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    (C : Set X) (target : ℝ → Set X)
    (hc : IsCompact C) (closed : ∀ a, IsClosed (target a))
    (force : ∀ f : X → ℝ, Continuous f → (∀ x ∈ C, f x = 1 ∨ f x = -1) →
      ∃ x ∈ C, x ∈ target (f x)) :
    ∃ x ∈ target 1, ∃ y ∈ target (-1), y ∈ connectedComponentIn C x := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let sign (b : Bool) : ℝ := if b then -1 else 1
  let T (b : Bool) := {x : C | x.val ∈ target (sign b)}
  have cl (b : Bool) : IsClosed (T b) := (closed _).preimage continuous_subtype_val
  have unavoidable : Continuation.Unavoidable T := by
    intro tag _ fibers
    let g : C → ℝ := fun x => sign (tag x)
    have cg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h : ∀ᶠ y in 𝓝 x, tag y = tag x :=
        (fibers (tag x)).isOpen.mem_nhds (show x ∈ {y | tag y = tag x} from rfl)
      exact (continuousAt_const (y := g x)).congr
        (h.mono fun _ he => congrArg sign he.symm)
    obtain ⟨f,hf⟩ := (⟨g,cg⟩ : C(C, ℝ)).exists_extension' hc.isClosed.isClosedEmbedding_subtypeVal
    have eq (x : C) : f x.val = sign (tag x) := congrFun hf x
    have signs (x : X) (hx : x ∈ C) : f x = 1 ∨ f x = -1 := by
      rw [eq ⟨x,hx⟩]
      unfold sign
      split <;> simp
    obtain ⟨x,hx,hit⟩ := force f f.continuous signs
    rw [eq ⟨x,hx⟩] at hit
    exact ⟨⟨x,hx⟩,hit⟩
  obtain ⟨z,hz⟩ := (Continuation.unavoidable_iff T cl).mp unavoidable
  obtain ⟨x,hx,tx⟩ := hz false
  obtain ⟨y,hy,ty⟩ := hz true
  refine ⟨x.val,tx,y.val,ty,?_⟩
  have pc : IsPreconnected ((Subtype.val : C → X) '' connectedComponent z) :=
    isPreconnected_connectedComponent.image _
      continuous_subtype_val.continuousOn
  have sub : (Subtype.val : C → X) '' connectedComponent z ⊆ C := by
    rintro _ ⟨w,_,rfl⟩
    exact w.property
  exact pc.subset_connectedComponentIn (mem_image_of_mem _ hx) sub (mem_image_of_mem _ hy)

end
end Tame.Ray.Box.ScaleArray
