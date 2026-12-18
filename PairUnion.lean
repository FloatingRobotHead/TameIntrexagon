module
public import DoubleBlocks

/-!
# Every ordered double point lies in a pair of admissible faces

Use the actual supports of the two barycentric vectors. Positioning
ensures disjointness and mobility of all their vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {X : Type} [TopologicalSpace X] {p : ConnectedCover X}
    {a : T → X} {U : Set X} {q : X → R3} {D : Upstairs p a U}

theorem Mesh.Positioned.pair_union {M : Mesh q D} {E : Upstairs p a U}
    (pos : M.Positioned E) {v : M.V → R3}
    (lin : ∀ z, q (E.shadow z) = affine v (M.coord z)) :
    ∀ x ∈ doubleCoords M.coord E.shadow,
      ∃ S T, admissible M.K M.W S T ∧ x ∈ facePair M.K v S T := by
  classical
  rintro _ ⟨⟨z,w⟩,⟨ne,e⟩,rfl⟩
  obtain ⟨sep,left,right⟩ := pos.2 z w ne e
  let supp (s : StandardDisk) := Finset.univ.filter fun i => (M.coord s).val i ≠ 0
  have mem (s : StandardDisk) (i : M.V) :
      i ∈ supp s ↔ (M.coord s).val i ≠ 0 := by simp [supp]
  have present' (s) : present M.K (supp s) :=
    ⟨_,(M.coord s).property,fun i hi => (mem s i).mp hi⟩
  have dim (s) : (supp s).card ≤ 3 := by
    have eq : (↑(supp s) : Set M.V) = {i | (M.coord s).val i ≠ 0} := Set.ext (mem s)
    rw [← Set.ncard_coe_finset,eq]
    exact M.dim _ (M.coord s).property
  have core (s) : (M.coord s).val ∈ M.K.core (supp s) :=
    ⟨(M.coord s).property,fun i hi => by_contra fun nz => hi ((mem s i).mpr nz)⟩
  refine ⟨supp z,supp w,⟨present' z,present' w,fun i hi => left i ((mem z i).mp hi),
    fun i hi => right i ((mem w i).mp hi),?_,dim z,dim w⟩,core z,core w,?_⟩
  · exact Finset.disjoint_left.mpr fun i hi hj =>
      (sep i).elim ((mem z i).mp hi) ((mem w i).mp hj)
  exact (lin z).symm.trans ((congrArg q e).trans (lin w))

end
end WeakSakuma.Position
end
