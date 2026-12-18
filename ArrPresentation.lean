module
public import EdgeView
public import ExteriorBoundary

/-!
# Realizing the compact exterior by its sign-face complex

The affine barycentric map is an embedding by compactness. Its image
is the given region. The exterior boundary charts therefore use the
same boundary as the one determined by the region's ambient interior.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Function Topology Radial Metric
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

def realize : ↥A.K.points → R3 := A.point ∘ Subtype.val

theorem realize_embedding : IsEmbedding A.realize := by
  letI : CompactSpace ↥A.K.points := isCompact_iff_compactSpace.mp A.K.compact
  have c : Continuous A.realize := A.point_continuous.comp continuous_subtype_val
  exact (c.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))).isEmbedding

theorem realize_range : range A.realize = A.region := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact A.point_in_region x.property
  intro y hy
  obtain ⟨p,hp,eq,_⟩ := A.surj y hy
  exact ⟨⟨p,hp⟩,eq⟩

variable {F : Domain → R3} {R : ℝ}

def presentation (eq : A.region = exterior F R) : Presentation F R where
  V := A.V
  K := A.K
  dim := A.dim
  e := A.realize
  emb := A.realize_embedding
  image := A.realize_range.trans eq

theorem chart_region (eq : A.region = exterior F R) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R)
    {m : R3} (hm : m ∈ A.region) (bd : m ∉ interior A.region) :
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩ := by
  let e := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  have same (p : ↥A.region) : p.val ∉ interior A.region ↔
      e.symm p ∈ (A.presentation eq).openPartᶜ := by
    change p.val ∉ interior A.region ↔ (e (e.symm p)).val ∉ inside F R
    rw [e.apply_symm_apply,← interior_exterior cf,← eq]
  exact BoundaryChartAt.pullback (e := e.symm.toOpenPartialHomeomorph)
    (D := (A.presentation eq).openPartᶜ) (mem_univ _) (fun p _ => same p)
    ((A.presentation eq).boundary_charts cf hi ho bound _ ((same ⟨m,hm⟩).mp bd))

end
end WeakSakuma.Arrangement
end
