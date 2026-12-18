module
public import RefineCollar
public import SquareTriangles
public import Statement

/-!
# One formulation of the relative PL replacement question

A disk may be replaced while fixing its boundary. At a cover step
the square must be embedded upstairs. Its image in three-space is
allowed to have crossings. At the base the projection is the identity.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Position
noncomputable section
variable {X : Type} [TopologicalSpace X] {a : T → X} {U : Set X}

/-- A geometric property of the specified curve in the specified space. -/
def PLReplace (q : X → R3) (a : T → X) (U : Set X) : Prop :=
  Spans a U → ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧
    Formulas slab (q ∘ d) ∧ (∀ s, d (rim s) = a s) ∧ (∀ x, ‖x‖ < 1 → d x ∈ U)

theorem replace_base {b : T → R3} {V : Set R3} (rep : PLReplace id b V) (h : Spans b V) :
    Nonempty (SquareFilling b V) := by
  obtain ⟨d,cd,inj,form,edge,inside⟩ := rep h
  exact ⟨⟨d,cd,inj,form,edge,inside⟩⟩

namespace Upstairs
variable {p : ConnectedCover X} (D : Upstairs p a U) {q : X → R3}

theorem mesh_from_square (cq : Continuous q) (two : p.Two)
    (ia : Injective a) (out : ∀ s, a s ∉ U)
    (rep : PLReplace (q ∘ p.q) (D.d ∘ diskBoundary) (p.q ⁻¹' U)) :
    ∃ E : Upstairs p a U, (∀ s, E.d (diskBoundary s) = D.d (diskBoundary s)) ∧
      Nonempty (Mesh q E) := by
  obtain ⟨d,cd,inj,form,edge,inside⟩ := rep ⟨D.d,D.emb,fun _ => rfl,D.inside⟩
  obtain ⟨e,rim',int⟩ := square_model
  let g := (slab.domRestrict d) ∘ e
  have cg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp cd).comp e.continuous
  have eg : IsClosedEmbedding g := cg.isClosedEmbedding
    (fun x y h => e.injective (Subtype.ext (inj (e x).property (e y).property h)))
  have bd (s) : g (diskBoundary s) = D.d (diskBoundary s) := by
    change d (e (diskBoundary s)).val = _
    rw [rim',edge]
    rfl
  let E : Upstairs p a U := ⟨g,eg,fun s => (congrArg p.q (bd s)).trans (D.edge s),
    fun z h => inside _ (int z h)⟩
  obtain ⟨T⟩ := (form.polyhedral ((cq.comp p.cov.continuous).comp_continuousOn cd)).triangles e
  have tri : TriangleMap (q ∘ E.shadow) := T
  exact ⟨E,bd,tri.mesh two ia out⟩
end Upstairs

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

def CoverReplace (W : H.Breakdown) : Prop :=
  PLReplace (P.e ∘ W.r.q ∘ W.p.q) (W.up.d ∘ diskBoundary)
    (W.p.q ⁻¹' regularPart W.r.q P.openPart)

theorem mesh_at_failure (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (W : H.Breakdown) (rep : CoverReplace W) :
    ∃ E : Upstairs W.p (W.A.f ∘ H.rimSource) (regularPart W.r.q P.openPart),
      (∀ s, E.d (diskBoundary s) = W.up.d (diskBoundary s)) ∧
        Nonempty (Mesh (P.e ∘ W.r.q) E) := by
  have base (s) : P.e (H.L.stage.f (H.rimSource s)) = slope F m s :=
    (H.down _).trans (h.boundary s)
  have inj : Injective (H.L.stage.f ∘ H.rimSource) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : H.L.stage.f (H.rimSource s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  obtain ⟨ia,oa⟩ := rim_at_level W.r H.rimSource P.openPart inj out
  exact W.up.mesh_from_square (P.emb.continuous.comp W.r.cont) W.two ia oa rep

end Presentation.Rise
end
end WeakSakuma
end
