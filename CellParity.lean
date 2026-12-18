module
public import PieceCells

/-!
# Parity of the borders of numbered pieces

Every vertex has even degree in a face boundary. Where two disjoint
collections meet along an edge, thinness gives exactly one triangle on
each side. Those edges cancel from the border of the union.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem degree_even (A : Finset (Fin S.sk.f)) (v : V) :
    Even (((S.sk.faceBoundary A).filter fun i => v ∈ (S.E i).val).card) := by
  obtain ⟨j,rfl⟩ := S.v.surjective v
  obtain ⟨C,fill,even⟩ := S.sk.boundary_even S.tri S.dis S.nerve.distinct A
  have eq : S.sk.faceBoundary A = C := by
    ext i
    simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.sk.fill_parity S.dis fill i
  have filters : (C.filter fun i => S.v j ∈ (S.E i).val) =
      C.filter fun i => S.sk.left i = j ∨ S.sk.right i = j := by
    ext i
    simp only [Finset.mem_filter,S.ends,S.v.injective.eq_iff]
    exact and_congr_right fun _ => or_congr eq_comm eq_comm
  rw [eq,filters]
  exact even j

private theorem used_iff (A : Finset (Fin S.sk.f)) (i : Fin S.sk.e) :
    i ∈ S.sk.usedEdges A ↔ 0 < (A.filter fun t => i ∈ S.sk.sidesOf t).card := by
  rw [Skeleton.usedEdges,Finset.mem_biUnion,Finset.card_pos]
  exact ⟨fun ⟨t,ht,hi⟩ => ⟨t,Finset.mem_filter.mpr ⟨ht,hi⟩⟩,
    fun ⟨t,h⟩ => ⟨t,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩⟩

private theorem border_iff (A : Finset (Fin S.sk.f)) (i : Fin S.sk.e) :
    i ∈ S.sk.faceBoundary A ↔ (A.filter fun t => i ∈ S.sk.sidesOf t).card % 2 = 1 := by
  simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,Nat.odd_iff]

theorem border_union {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R)) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    J ⊆ S.sk.faceBoundary L ∧ J ⊆ S.sk.faceBoundary R ∧
      S.sk.faceBoundary (L ∪ R) = (S.sk.faceBoundary L ∪ S.sk.faceBoundary R) \ J := by
  have count (i : Fin S.sk.e) :
      ((L ∪ R).filter fun t => i ∈ S.sk.sidesOf t).card =
        (L.filter fun t => i ∈ S.sk.sidesOf t).card +
        (R.filter fun t => i ∈ S.sk.sidesOf t).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)]
  have shared (i) (h : i ∈ S.sk.usedEdges L ∩ S.sk.usedEdges R) :
      i ∈ S.sk.faceBoundary L ∧ i ∈ S.sk.faceBoundary R := by
    have le := thin i
    rw [count] at le
    rw [Finset.mem_inter,S.used_iff,S.used_iff] at h
    rw [S.border_iff,S.border_iff]
    omega
  refine ⟨fun i hi => (shared i hi).1,fun i hi => (shared i hi).2,?_⟩
  ext i
  have le := thin i
  rw [count] at le
  rw [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,S.used_iff,S.used_iff,
    S.border_iff,S.border_iff,S.border_iff,count]
  omega

end
end WeakSakuma.Terminal.Numbered
end
