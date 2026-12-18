module
public import PlanarOpen
public import DiskPatch

/-!
# Counting triangles at an interior edge of a disk

The map from opposite vertices to triangles is a bijection. The
local argument requires only a homeomorphism with the standard disk.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function DiskEdge
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (K : Tower.Complex V)

theorem disk_pair (coord : StandardDisk ≃ₜ ↥K.points)
    (_dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3)
    (z : StandardDisk) (hz : ‖z.val‖ < 1) (supp : Finset V)
    (hs : ∀ i, i ∈ supp ↔ (coord z).val i ≠ 0) (card : supp.card = 2) :
    {S : Finset V | S.card = 3 ∧ supp ⊆ S ∧ ∃ x ∈ K.points, ∀ i ∈ S, x i ≠ 0}.ncard = 2 := by
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp card
  have h (k) : (coord z).val k ≠ 0 ↔ k = i ∨ k = j := by simp [← hs,e]
  have op : PlaneRule := fun {_ _ _} => plane_interior
  have count' := DiskEdge.count coord op (coord z) (by simpa using hz) ij h
  have off (k) (hk : k ∈ wings K i j) : k ∉ supp := by simp [e,hk.1,hk.2.1]
  rw [← count']
  symm
  refine Set.ncard_congr (fun k _ => insert k supp) ?_ ?_ ?_
  · intro k hk
    obtain ⟨x,hi,hj,ha⟩ := hk.2.2
    refine ⟨by rw [Finset.card_insert_of_notMem (off k hk),card],Finset.subset_insert _ _,
      _,x.property,?_⟩
    intro a ma
    rw [e] at ma
    simp only [Finset.mem_insert,Finset.mem_singleton] at ma
    rcases ma with rfl|rfl|rfl
    · exact ha
    · exact hi
    exact hj
  · intro k l hk _ eq
    change insert k supp = insert l supp at eq
    have inc := Finset.mem_insert_self k supp
    rw [eq,Finset.mem_insert] at inc
    exact inc.resolve_right (off k hk)
  · rintro S ⟨c,sub,x,hx,p⟩
    have lt : supp ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [← eq,card] at c; contradiction⟩
    obtain ⟨k,m,n⟩ := Finset.exists_of_ssubset lt
    have miss : k ≠ i ∧ k ≠ j := by simpa [e] using n
    have hk : k ∈ wings K i j :=
      ⟨miss.1,miss.2,⟨x,hx⟩,p i (sub (by simp [e])),p j (sub (by simp [e])),p k m⟩
    exact ⟨k,hk,Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨m,sub⟩)
      (by rw [c,Finset.card_insert_of_notMem n,card])⟩

end
end WeakSakuma.Tower.Complex
end
