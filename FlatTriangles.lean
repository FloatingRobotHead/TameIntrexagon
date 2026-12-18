module
public import FlatTools
public import SimplexHulls
public import TriangleMap

/-!
# The planes and lines containing finite triangular images

A linear image of a convex hull on at most n+1 points is contained
in an affine subspace of dimension at most n. Empty hulls may be omitted.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem span_bound {s : Set E} (fin : s.Finite) (ne : s.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ s).direction + 1 ≤ s.ncard := by
  obtain ⟨x,hx⟩ := ne
  let f := fun y : E => y -ᵥ x
  let T := f '' (s \ {x})
  have ft : T.Finite := fin.diff.image f
  letI := ft.fintype
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right_ne ℝ hx,
    ← Set.ncard_diff_singleton_add_one hx fin]
  apply Nat.add_le_add_right
  have h : Module.finrank ℝ (Submodule.span ℝ T) ≤ T.ncard := by
    rw [Set.ncard_eq_toFinset_card T ft]
    exact finrank_span_le_card _
  exact h.trans (Set.ncard_image_le fin.diff)

theorem FiniteHulls.flat_image {S : Set E} {n : ℕ} (h : FiniteHulls S (n+1))
    (L : E →ₗ[ℝ] F) : FlatCover (L '' S) n := by
  obtain ⟨A,fin,bound,rfl⟩ := h
  let Z := {s ∈ A | s.Nonempty}
  let B (s : Set E) := affineSpan ℝ (L '' s)
  refine ⟨B '' Z,(fin.subset (show Z ⊆ A from fun _ p => p.1)).image B,?_,?_⟩
  · rintro _ ⟨s,⟨hs,ne⟩,rfl⟩
    obtain ⟨f,le⟩ := bound _ hs
    exact Nat.le_of_succ_le_succ ((span_bound (f.image L) (ne.image L)).trans
      ((Set.ncard_image_le f).trans le))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp hx
  refine ⟨B s,⟨s,⟨hs,convexHull_nonempty_iff.mp ⟨_,m⟩⟩,rfl⟩,?_⟩
  have t : L x ∈ L '' convexHull ℝ s := ⟨x,m,rfl⟩
  rw [LinearMap.image_convexHull] at t
  exact convexHull_subset_affineSpan _ t

theorem FiniteHulls.lines {S : Set R3} (h : FiniteHulls S 2) : FlatCover S 1 := by
  exact (h.flat_image (LinearMap.id : R3 →ₗ[ℝ] R3)).mono fun x hx => ⟨x,hx,rfl⟩

theorem Position.TriangleMap.planes {f : StandardDisk → R3} (M : Position.TriangleMap f) :
    FlatCover (range f) 2 := by
  let L : (M.V → ℝ) →ₗ[ℝ] R3 := ∑ i, (LinearMap.proj i).smulRight (M.v i)
  apply ((M.K.hulls M.dim).flat_image L).mono
  rintro _ ⟨z,rfl⟩
  refine ⟨_,(M.coord z).property,?_⟩
  rw [M.linear]
  simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,Position.affine]

end
end WeakSakuma
end
