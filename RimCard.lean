module
public import Piece
public import PieceInduct

/-!
# Shared vertices of two pieces bounded by a cycle

Each rim edge has two endpoints and each endpoint belongs to two rim
edges. Their counts coincide. Euler inclusion-exclusion then excludes
any further shared vertices when both pieces have Euler characteristic
one and the union has Euler characteristic at least two.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton

variable (S : Skeleton)

theorem rim_card (P : Finset (Fin S.e)) (dis : ∀ i, S.left i ≠ S.right i)
    (degree : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2) :
    (P.biUnion fun i => {S.left i,S.right i}).card = P.card := by
  let D := P.biUnion fun i => {S.left i,S.right i}
  have row (v) (hv : v ∈ D) :
      (∑ i ∈ P, if S.left i = v ∨ S.right i = v then (1 : ℕ) else 0) = 2 := by
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hv
    have inc : S.left i = v ∨ S.right i = v := by simpa [eq_comm] using h
    have pos := Finset.card_pos.mpr
      (show (P.filter fun i => S.left i = v ∨ S.right i = v).Nonempty from
        ⟨i,Finset.mem_filter.mpr ⟨hi,inc⟩⟩)
    rw [Finset.sum_boole]
    exact (degree v).resolve_left pos.ne'
  have col (i) (hi : i ∈ P) :
      (∑ v ∈ D, if S.left i = v ∨ S.right i = v then (1 : ℕ) else 0) = 2 := by
    have sub : ({S.left i,S.right i} : Finset (Fin S.v)) ⊆ D :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩
    have eq : D.filter (fun v => S.left i = v ∨ S.right i = v) = {S.left i,S.right i} := by
      ext v
      rw [Finset.mem_filter]
      have e : S.left i = v ∨ S.right i = v ↔ v ∈ ({S.left i,S.right i} : Finset _) := by
        simp [eq_comm]
      rw [e]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [Finset.sum_boole,eq,Finset.card_pair (dis i)]
    norm_num
  have total := Finset.sum_congr (s₁ := D) rfl row
  rw [Finset.sum_comm,Finset.sum_congr rfl col] at total
  simp only [Finset.sum_const,smul_eq_mul] at total
  change D.card = P.card
  omega

theorem paired_inter {A B : Finset (Fin S.f)} {P : Finset (Fin S.e)}
    (disj : Disjoint A B) (a : S.euler A = 1) (b : S.euler B = 1)
    (h : 2 ≤ S.euler (A ∪ B)) (eq : S.usedEdges A ∩ S.usedEdges B = P)
    (dis : ∀ i, S.left i ≠ S.right i)
    (degree : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2) :
    S.usedVertices A ∩ S.usedVertices B =
      (S.usedEdges A ∩ S.usedEdges B).biUnion (fun i => {S.left i,S.right i}) := by
  have counts := S.pieces_euler disj
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,l,p⟩,Finset.mem_biUnion.mpr ⟨i,r,p⟩⟩
  rw [eq,S.rim_card P dis degree]
  rw [eq] at counts
  omega

end WeakSakuma.Terminal.Skeleton
end
