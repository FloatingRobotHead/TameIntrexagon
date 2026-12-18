module
public import CellParity

/-!
# Joining two regular triangle collections along their common edges

At a shared vertex each border contributes two incident edges.
The common edges cancel in pairs. Thus precisely the tips of the
shared edge set remain on the new border. Away from that set each
vertex belongs to at most one of the two collections.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section

variable {V X : Type} {U : V → Set X} (S : Numbered U)

private theorem boundary_used (A : Finset (Fin S.sk.f)) :
    S.sk.faceBoundary A ⊆ S.sk.usedEdges A := by
  intro i hi
  have p : Odd (A.filter fun t => i ∈ S.sk.sidesOf t).card := (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := Finset.card_pos.mp p.pos
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mp ht⟩

private abbrev incident (v : V) (A : Finset (Fin S.sk.e)) :=
  A.filter fun i => v ∈ (S.E i).val

private theorem at_vertex (v : V) (A : Finset (Fin S.sk.e)) :
    0 < (S.incident v A).card ↔
      S.v.symm v ∈ A.biUnion (fun i => {S.sk.left i,S.sk.right i}) := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨a,p⟩ := Finset.mem_filter.mp h
    refine Finset.mem_biUnion.mpr ⟨i,a,?_⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using
      (S.ends _ _).mp p
  intro h
  obtain ⟨i,a,p⟩ := Finset.mem_biUnion.mp h
  refine ⟨i,Finset.mem_filter.mpr ⟨a,(S.ends _ _).mpr ?_⟩⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using p

private theorem degree_join {A B J C : Finset (Fin S.sk.e)}
    (inter : A ∩ B = J) (eq : C = (A ∪ B) \ J) (v : V)
    (ra : (S.incident v A).card ≤ 2) (rb : (S.incident v B).card ≤ 2)
    (ea : Even (S.incident v A).card) (eb : Even (S.incident v B).card)
    (meet : 0 < (S.incident v A).card → 0 < (S.incident v B).card →
      0 < (S.incident v J).card) :
    (S.incident v C).card ≤ 2 ∧ (0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) := by
  have ij : S.incident v A ∩ S.incident v B = S.incident v J := by
    rw [← inter]
    ext i
    simp only [incident,Finset.mem_inter,Finset.mem_filter]
    tauto
  have cj : S.incident v C = (S.incident v A ∪ S.incident v B) \ S.incident v J := by
    rw [eq]
    ext i
    simp only [incident,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have a : S.incident v J ⊆ S.incident v A := ij ▸ Finset.inter_subset_left
  have b : S.incident v J ⊆ S.incident v B := ij ▸ Finset.inter_subset_right
  have la := Finset.card_le_card a
  have lb := Finset.card_le_card b
  have sum := Finset.card_union_add_card_inter (S.incident v A) (S.incident v B)
  rw [ij] at sum
  have diff := Finset.card_sdiff_add_card_eq_card (a.trans
    (Finset.subset_union_left (s₂ := S.incident v B)))
  rw [← cj] at diff
  rw [Nat.even_iff] at ea eb
  omega

private theorem common_line_point {i j : Fin S.sk.e} (diff : i ≠ j)
    {s : Set V} (ne : s.Nonempty) (hi : s ⊆ (↑(S.E i).val : Set V))
    (hj : s ⊆ (↑(S.E j).val : Set V)) : ∃ v, s = {v} := by
  obtain ⟨v,hv⟩ := ne
  refine ⟨v,Set.eq_singleton_iff_unique_mem.mpr ⟨hv,?_⟩⟩
  intro w hw
  by_contra d
  have same (k : Fin S.sk.e) (hk : s ⊆ (↑(S.E k).val : Set V)) :
      ({w,v} : Set V) = (↑(S.E k).val : Set V) := by
    apply Set.eq_of_subset_of_ncard_le
    · exact Set.Subset.trans (by simp [Set.insert_subset_iff,hw,hv] : ({w,v} : Set V) ⊆ s) hk
    · rw [Set.ncard_pair d,Set.ncard_coe_finset,(S.E k).property.1]
    · exact Finset.finite_toSet _
  exact diff (S.E.injective (Subtype.ext (Finset.coe_inj.mp ((same i hi).symm.trans (same j hj)))))

private theorem lines_join {A B J C : Finset (Fin S.sk.e)}
    (eq : C = (A ∪ B) \ J)
    (deg : ∀ v : V, 0 < (S.incident v J).card →
      (0 < (S.incident v C).card ↔ (S.incident v J).card = 1)) :
    S.lines C = (S.lines A ∪ S.lines B) \ (S.lines J \ S.tips J) := by
  ext s
  constructor
  · rintro ⟨ne,i,hi,h⟩
    have m := hi
    rw [eq,Finset.mem_sdiff,Finset.mem_union] at m
    refine ⟨m.1.imp (fun a => ⟨ne,i,a,h⟩) (fun b => ⟨ne,i,b,h⟩),?_⟩
    rintro ⟨⟨_,j,hj,g⟩,out⟩
    have d : i ≠ j := fun e => m.2 (e.symm ▸ hj)
    obtain ⟨v,rfl⟩ := S.common_line_point d ne h g
    have p : 0 < (S.incident v J).card := Finset.card_pos.mpr
      ⟨j,Finset.mem_filter.mpr ⟨hj,g (Set.mem_singleton _)⟩⟩
    exact out ⟨v,rfl,(deg v p).mp (Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨hi,h (Set.mem_singleton _)⟩⟩)⟩
  rintro ⟨ab,avoid⟩
  have inc : s ∈ S.lines (A ∪ B) := by
    rcases ab with ⟨ne,i,hi,h⟩|⟨ne,i,hi,h⟩
    · exact ⟨ne,i,Finset.mem_union_left _ hi,h⟩
    exact ⟨ne,i,Finset.mem_union_right _ hi,h⟩
  obtain ⟨ne,i,hi,h⟩ := inc
  by_cases m : i ∈ J
  · have tip : s ∈ S.tips J := by_contra fun n => avoid ⟨⟨ne,i,m,h⟩,n⟩
    obtain ⟨v,rfl,p⟩ := tip
    have pos : 0 < (S.incident v J).card := p.symm ▸ (by decide : 0 < (1:ℕ))
    obtain ⟨j,hj⟩ := Finset.card_pos.mp ((deg v pos).mpr p)
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
    exact ⟨ne,j,a,Set.singleton_subset_iff.mpr b⟩
  exact ⟨ne,i,by rw [eq]; exact Finset.mem_sdiff.mpr ⟨hi,m⟩,h⟩

theorem cell_join {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (thin : S.sk.thin (L ∪ R))
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun i => {S.sk.left i,S.sk.right i}))
    (regL : S.regular L) (regR : S.regular R) :
    let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
    S.regular (L ∪ R) ∧ S.lines J ⊆ S.border L ∩ S.border R ∧
      S.border (L ∪ R) = (S.border L ∪ S.border R) \ (S.lines J \ S.tips J) := by
  let J := S.sk.usedEdges L ∩ S.sk.usedEdges R
  obtain ⟨l,r,eq⟩ := S.border_union dis thin
  have common : S.sk.faceBoundary L ∩ S.sk.faceBoundary R = J :=
    Finset.Subset.antisymm (fun i hi =>
      Finset.mem_inter.mpr ⟨S.boundary_used _ (Finset.mem_inter.mp hi).1,
        S.boundary_used _ (Finset.mem_inter.mp hi).2⟩) (Finset.subset_inter l r)
  have used (v : V) (A) (p : 0 < (S.incident v (S.sk.faceBoundary A)).card) :
      S.v.symm v ∈ S.sk.usedVertices A :=
    (S.at_vertex v (S.sk.usedEdges A)).mp
      (p.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ (S.boundary_used A))))
  have meet (v : V) (a : 0 < (S.incident v (S.sk.faceBoundary L)).card)
      (b : 0 < (S.incident v (S.sk.faceBoundary R)).card) : 0 < (S.incident v J).card :=
    (S.at_vertex v J).mpr (verts ▸ Finset.mem_inter.mpr ⟨used v L a,used v R b⟩)
  have proof (v : V) := S.degree_join common eq v (regL v) (regR v)
    (S.degree_even L v) (S.degree_even R v) (meet v)
  refine ⟨fun v => (proof v).1,?_,S.lines_join eq (fun v => (proof v).2)⟩
  rintro s ⟨ne,i,hi,h⟩
  exact ⟨⟨ne,i,l hi,h⟩,⟨ne,i,r hi,h⟩⟩

end
end WeakSakuma.Terminal.Numbered
end
