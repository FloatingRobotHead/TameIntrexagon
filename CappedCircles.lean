module

public import OrientedFaces
public import SimplexHulls
public import FlatCap
public import FlatExist
public import SegmentLoops

/-!
# Closed double curves and the disks they bound

The two-to-one bound and the orientation computation give simple
projected circles. The finite segment description supplies an embedded filling in the source for each parameterized circle.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Position
noncomputable section

structure CappedCircles {X : Type} [TopologicalSpace X] (f : StandardDisk → X) (U : Set X) where
  L : Type
  [finite : Fintype L]
  γ : L → T → StandardDisk
  emb : ∀ i, IsEmbedding (γ i)
  sep : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))
  locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i s, γ i s = z
  projected : ∀ i, IsEmbedding (f ∘ γ i)
  cap : ∀ i, ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
    ∀ s, d (diskBoundary s) = γ i s
  inside : ∀ i, range (f ∘ γ i) ⊆ U

attribute [instance] CappedCircles.finite

namespace Position.Mesh.Positioned
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem capped (pos : M.Positioned E) (protect : M.Protected E)
    (two : p.Two) (loc : IsLocallyInjective q) :
    Nonempty (CappedCircles E.shadow U) := by
  obtain ⟨L,inst,δ,emb,sep,locus,proj⟩ := pos.circles protect two loc
  refine ⟨⟨L,δ,emb,sep,locus,proj,?_,?_⟩⟩
  · intro i
    have h := loop_hulls M.coord (pos.segments two loc) δ emb sep locus i
    obtain ⟨C⟩ := flat_loop_of_hulls M.coord (M.K.hulls M.dim) h
    exact C.cap ((emb i).continuous.isClosedEmbedding (emb i).injective)
  · rintro i _ ⟨s,rfl⟩
    obtain ⟨w,ne,e⟩ := (locus _).mpr ⟨i,s,rfl⟩
    have small : ‖(δ i s).val‖ < M.b := lt_of_not_ge fun h => ne (protect _ w h e)
    exact E.inside _ ((small.trans M.lt).trans M.small)

end Position.Mesh.Positioned
end
end WeakSakuma
end
