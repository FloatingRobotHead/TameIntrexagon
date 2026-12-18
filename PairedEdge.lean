module
public import SurfacePieces
public import CellParity
public import CellIntersection
public import PieceInduct

/-!
# The common edges of the two sides

Their common edges are precisely the rim, and the union is closed.
Every closed subcollection of a thin surface contains all neighboring
triangles across its edges.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation.Numbering
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} {D : H.Triangulation}
  {N : D.Numbering} {L A B : Finset (Fin N.sk.f)}

theorem SurfaceData.paired_edge (d : N.SurfaceData L) (subA : A ⊆ L) (subB : B ⊆ L)
    (dis : Disjoint A B) (a : N.SideData A) (b : N.SideData B) :
    N.sk.usedEdges A ∩ N.sk.usedEdges B = N.rimEdges ∧
      (∀ x : Vec N.sk.e, ∑ t ∈ A ∪ B, N.sk.d₁ x t = 0) := by
  have thin : N.sk.thin (A ∪ B) := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.union_subset subA subB))).trans
      (d.thin i)
  have sub : N.sk.usedEdges A ∩ N.sk.usedEdges B ⊆ N.sk.faceBoundary A :=
    (N.full.border_union dis thin).1
  rw [a.rim] at sub
  have used {Y} (h : N.SideData Y) (i : Fin N.sk.e) (hi : i ∈ N.rimEdges) :
      i ∈ N.sk.usedEdges Y := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp ((h.chain.parity i).mpr hi).pos
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mp ht⟩
  refine ⟨Finset.Subset.antisymm sub (fun i hi =>
    Finset.mem_inter.mpr ⟨used a i hi,used b i hi⟩),fun x => ?_⟩
  rw [Finset.sum_union dis,a.chain.boundary,b.chain.boundary,ZModModule.add_self]

theorem SurfaceData.closed_edge (d : N.SurfaceData L) (sub : A ⊆ L)
    (closed : ∀ x : Vec N.sk.e, ∑ t ∈ A, N.sk.d₁ x t = 0)
    {t : Fin N.sk.f} {i : Fin N.sk.e} (ht : t ∈ L) (side : i ∈ N.sk.sidesOf t)
    (hi : i ∈ N.sk.usedEdges A) : t ∈ A := by
  obtain ⟨u,hu,su⟩ := Finset.mem_biUnion.mp hi
  have pos : 0 < (A.filter fun s => i ∈ N.sk.sidesOf s).card :=
    Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,su⟩⟩
  have no : ¬ Odd (A.filter fun s => i ∈ N.sk.sidesOf s).card := by
    have parity := N.sk.fill_parity N.distinct (A := ∅)
      (fun x => (closed x).trans (Finset.sum_empty.symm)) i
    exact mt parity.mp (Finset.notMem_empty i)
  rw [Nat.odd_iff] at no
  have le := d.thin i
  have eq := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset_filter (fun s => i ∈ N.sk.sidesOf s) sub) (by omega)
  have mem : t ∈ L.filter fun s => i ∈ N.sk.sidesOf s :=
    Finset.mem_filter.mpr ⟨ht,side⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).1

end
end WeakSakuma.Presentation.Rise.Triangulation.Numbering
end
