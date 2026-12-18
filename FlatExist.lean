module
public import FlatLoop
public import PlanarSigns

/-!
# Marking a polygonal circle in a realization of the disk

Refine the source and the marked set together. The sign faces in the marked set
have dimension at most one because this set is covered by finitely many
segments.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Tower
noncomputable section
variable {γ : T → StandardDisk}

theorem flat_loop_of_hulls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {k : ℕ}
    (e : StandardDisk ≃ₜ ↥M)
    (hull : FiniteHulls M k) (h : FiniteHulls (range fun s => (e (γ s)).val) 2) :
    Nonempty (FlatLoop γ) := by
  have compact : IsCompact M := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨J,inst,A,reg,mark,_⟩ := common_cells compact hull.forget h.forget
    (fun i : Empty => Empty.elim i)
  let f := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))
  let d := f.trans e.symm
  have eq (x : ↥A.K.points) : (e (d x)).val = A.point x.val :=
    congrArg Subtype.val (e.apply_symm_apply (f x))
  have mem (x : ↥A.K.points) :
      d x ∈ range γ ↔ A.point x.val ∈ range (fun s => (e (γ s)).val) := by
    rw [← eq]
    constructor
    · rintro ⟨s,r⟩
      exact ⟨s,congrArg (fun z => (e z).val) r⟩
    rintro ⟨s,r⟩
    exact ⟨s,e.injective (Subtype.ext r)⟩
  refine ⟨⟨A.V,A.K,d,A.vertex_used,?_,?_⟩⟩
  · exact ⟨{i | A.center i ∈ range (fun s => (e (γ s)).val)},
      fun x => (mem x).trans (A.point_marked_iff mark x.property)⟩
  · exact fun x hx => A.cover_dim h mark x.property ((mem x).mp hx)

end
end WeakSakuma
end
