module
public import SheetCoordinates
public import FlatCover

/-!
# Lifting the flat covers of a projected disk and its boundary

Every graph formula maps each affine subspace into another of at most
the same dimension. The same extra coordinates work on the disk and
on its prescribed boundary.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem FlatCover.with_graph {X J : Type} [Fintype J] {n : ℕ} {f : X → R3}
    {g : X → J → ℝ} {A : Set (R3 →ᵃ[ℝ] (J → ℝ))} (h : FlatCover (range f) n)
    (fin : A.Finite) (sel : ∀ x, ∃ a ∈ A, g x = a (f x)) :
    FlatCover (range (fun x => (f x,g x))) n := by
  obtain ⟨S,fs,dim,cover⟩ := h
  let G (a : R3 →ᵃ[ℝ] (J → ℝ)) := (AffineMap.id ℝ R3).prod a
  let M (a : R3 →ᵃ[ℝ] (J → ℝ)) (s : AffineSubspace ℝ R3) := s.map (G a)
  refine ⟨image2 M A S,fin.image2 M fs,?_,?_⟩
  · rintro _ ⟨a,_,s,hs,rfl⟩
    unfold M
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (dim s hs)
  rintro _ ⟨x,rfl⟩
  obtain ⟨s,hs,m⟩ := cover _ (mem_range_self x)
  obtain ⟨a,ha,e⟩ := sel x
  refine ⟨M a s,⟨a,ha,s,hs,rfl⟩,AffineSubspace.mem_map.mpr ⟨f x,m,?_⟩⟩
  exact Prod.ext rfl e.symm

theorem lift_flat {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    ∃ (J : Type) (_ : Fintype J) (g : StandardDisk → J → ℝ),
      IsEmbedding (fun x => (f x,g x)) ∧ FlatCover (range (fun x => (f x,g x))) 2 ∧
      FlatCover (range ((fun x => (f x,g x)) ∘ diskBoundary)) 1 := by
  obtain ⟨J,inst,g,emb,A,fin,sel⟩ := sheet_coordinates cf loc
  exact ⟨J,inst,g,emb,planes.with_graph fin sel,
    lines.with_graph (g := g ∘ diskBoundary) fin (fun s => sel (diskBoundary s))⟩

end
end WeakSakuma
end
