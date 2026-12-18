module
public import SakumaIV
public import FlatTriangles

/-!
# The terminal boundary disk projects into finitely many planes

Use the disk from the same pair of supports as the triangulated
realization. This retains both the prescribed rim and the affine
description of its projection.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

theorem TerminalResult.flat_boundary (top : H.TerminalResult m) :
    ∃ g : StandardDisk → H.B.X, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = H.curve s) ∧ range g ⊆ H.interiorSetᶜ ∧
      FlatCover (range ((P.e ∘ H.r.q) ∘ g)) 2 := by
  obtain ⟨D,N,A,B,pair,realize⟩ := top.realization
  obtain ⟨g,eg,rg,bg⟩ := pair.disks A (.inl rfl)
  obtain ⟨M,_⟩ := realize g eg (.inl rg)
  refine ⟨g,eg,bg,?_,M.planes⟩
  rw [rg]
  exact subset_union_left.trans pair.outside

end
end WeakSakuma.Presentation.Rise
end
