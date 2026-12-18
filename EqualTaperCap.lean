module

public import StrongAnchorPatchDef

@[expose] public section

/-! Intersecting the support with an ambient cutoff does not change
the saturated set of original bases when the cutoff is one nearby. -/
namespace Tame.Ray.Box
open Set
noncomputable section
variable {K : Knot} {D : ConeTest K} {P I V : Set Space}
    {Z : Set FourPoints} {α : FourPoints → ℝ}

theorem AnchorPatch.cap {U V₀ Z₀ : Set FourPoints} (patch : AnchorPatch D P I V U Z α)
    (hb : D.B ∩ Z ⊆ V₀) (sub : V₀ ⊆ interior Z₀) :
    D.B ∩ labelFrames (P,I,I) ⊆ interior (Z ∩ Z₀) ∧
    D.B ∩ (Z ∩ Z₀) = D.B ∩ interior (Z ∩ Z₀) ∧
    (∀ Q ∈ Support.planes K, ∀ C ⊆ InSection K Q, IsConnected C →
      (C ∩ (D.B ∩ (Z ∩ Z₀))).Nonempty → Disjoint C (D.B \ (Z ∩ Z₀))) := by
  have cap : D.B ∩ Z ⊆ interior (Z ∩ Z₀) := by
    rw [interior_inter]
    exact subset_inter (fun _ h => (show _ ∈ D.B ∩ interior Z by
      rw [← patch.clopen]; exact h).2) (hb.trans sub)
  refine ⟨fun _ h => cap ⟨h.1,interior_subset (patch.covered h)⟩,
    Subset.antisymm (fun _ h => ⟨h.1,cap ⟨h.1,h.2.1⟩⟩)
      (fun _ h => ⟨h.1,interior_subset h.2⟩),?_⟩
  rintro Q hQ C c conn ⟨v,hv,hD,hZ,_⟩
  have dis := patch.saturated Q hQ C c conn ⟨v,hv,hD,hZ⟩
  exact disjoint_left.mpr fun _ hy h => disjoint_left.mp dis hy
    ⟨h.1,fun m => h.2 (interior_subset (cap ⟨h.1,m⟩))⟩

end
end Tame.Ray.Box
