module
public import Piece

/-!
# Decomposing a connected collection of triangles

If the shared edges number one or two, their endpoints already
outnumber those edges. Inclusion and exclusion, together with the
Euler upper bounds for the parts, then prohibit any other shared
vertex. Both parts attain the same Euler bound, so the decomposition
can be repeated until only individual triangles remain.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section

variable (S : Skeleton) {X : Type} {U : Fin S.v → Set X}

/-- In a simple graph one or two edges span more vertices than edges. -/
theorem short_edges (nerve : S.Nerve U) {J : Finset (Fin S.e)}
    (ne : J.Nonempty) (few : J.card ≤ 2) :
    J.card < (J.biUnion (fun i => {S.left i,S.right i})).card := by
  let edge := fun i => ({S.left i,S.right i} : Finset (Fin S.v))
  change J.card < (J.biUnion edge).card
  have two (i) : (edge i).card = 2 := Finset.card_pair (nerve.distinct i)
  by_contra! low
  have same (i) (hi : i ∈ J) : edge i = J.biUnion edge :=
    Finset.eq_of_subset_of_card_le (Finset.subset_biUnion_of_mem edge hi)
      ((low.trans few).trans_eq (two i).symm)
  obtain ⟨a,ha⟩ := ne
  have size : J.card = 2 := few.antisymm (by rwa [← same a ha,two] at low)
  obtain ⟨i,j,nij,eq⟩ := Finset.card_eq_two.mp size
  have eqij := (same i (by simp [eq])).trans (same j (by simp [eq])).symm
  have l : S.left j ∈ edge i := by rw [eqij]; simp [edge]
  have r : S.right j ∈ edge i := by rw [eqij]; simp [edge]
  apply nij
  apply nerve.unique (a := i) (b := j) (u := S.left i) (v := S.right i) (Or.inl ⟨rfl,rfl⟩)
  simp only [edge,Finset.mem_insert,Finset.mem_singleton] at l r
  rcases l with l|l <;> rcases r with r|r
  · exact (nerve.distinct j (l.trans r.symm)).elim
  · exact Or.inl ⟨l,r⟩
  · exact Or.inr ⟨l,r⟩
  exact (nerve.distinct j (l.trans r.symm)).elim

theorem pieces_euler {L R : Finset (Fin S.f)} (dis : Disjoint L R) :
    S.euler L + S.euler R = S.euler (L ∪ R) +
      ((S.usedVertices L ∩ S.usedVertices R).card : ℤ) -
      (S.usedEdges L ∩ S.usedEdges R).card := by
  have edges : S.usedEdges (L ∪ R) = S.usedEdges L ∪ S.usedEdges R :=
    Finset.union_biUnion
  have verts : S.usedVertices (L ∪ R) = S.usedVertices L ∪ S.usedVertices R := by
    unfold usedVertices
    rw [edges,Finset.union_biUnion]
  have ec := Finset.card_union_add_card_inter (S.usedEdges L) (S.usedEdges R)
  have vc := Finset.card_union_add_card_inter (S.usedVertices L) (S.usedVertices R)
  unfold euler
  rw [edges,verts,Finset.card_union_of_disjoint dis]
  omega

private theorem cut_edges_free {L R : Finset (Fin S.f)} (dis : Disjoint L R)
    (thin : S.thin (L ∪ R)) (ne : (S.usedEdges L ∩ S.usedEdges R).Nonempty) :
    S.free L ∧ S.free R := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨l,r⟩ := Finset.mem_inter.mp hi
  obtain ⟨a,ha,al⟩ := Finset.mem_biUnion.mp l
  obtain ⟨b,hb,br⟩ := Finset.mem_biUnion.mp r
  have left : 0 < (L.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,al⟩⟩
  have right : 0 < (R.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,br⟩⟩
  have bound := thin i
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)] at bound
  exact ⟨⟨i,by omega⟩,⟨i,by omega⟩⟩

theorem piece_induct (nerve : S.Nerve U)
    (upper : ∀ {B}, S.dualConnected B → S.free B → S.thin B → S.euler B ≤ 1)
    (split : ∀ {B}, S.dualConnected B → S.free B → 1 < B.card →
      ∃ L R, L ∪ R = B ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
        ∃ t ∈ B, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
          (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
          (S.usedEdges L ∩ S.usedEdges R).card ≤ 2)
    (good : Finset (Fin S.f) → Prop)
    (single : ∀ t, good {t})
    (glue : ∀ L R, Disjoint L R → S.thin (L ∪ R) →
      (∃ t ∈ L ∪ R, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2) →
      S.usedVertices L ∩ S.usedVertices R =
        (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i}) →
      good L → good R → good (L ∪ R))
    {A : Finset (Fin S.f)} (con : S.dualConnected A) (fr : S.free A)
    (thin : S.thin A) (lower : 1 ≤ S.euler A) : good A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases large : 1 < A.card
    · obtain ⟨L,R,rfl,dis,cl,cr,meet⟩ := split con fr large
      obtain ⟨t,ht,ne,sub,few⟩ := meet
      obtain ⟨fl,fr⟩ := S.cut_edges_free dis thin ne
      have tl : S.thin L := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans (thin i)
      have tr : S.thin R := fun i =>
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans (thin i)
      have ul := upper cl fl tl
      have ur := upper cr fr tr
      have counts := S.pieces_euler dis
      have shared : (S.usedEdges L ∩ S.usedEdges R).biUnion (fun i => {S.left i,S.right i})
          ⊆ S.usedVertices L ∩ S.usedVertices R := by
        intro v hv
        obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,a,p⟩,Finset.mem_biUnion.mpr ⟨i,b,p⟩⟩
      have size := Finset.card_le_card shared
      have min := S.short_edges nerve ne few
      have left : L ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cr.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
          ⟨a,Finset.mem_union_right _ ha,Finset.disjoint_left.mp dis.symm ha⟩
      have right : R ⊂ L ∪ R := by
        obtain ⟨a,ha⟩ := cl.1
        exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
          ⟨a,Finset.mem_union_left _ ha,Finset.disjoint_left.mp dis ha⟩
      exact glue L R dis thin ⟨t,ht,ne,sub,few⟩ (Finset.eq_of_subset_of_card_le shared (by omega)).symm
        (ih L left cl fl tl (by omega)) (ih R right cr fr tr (by omega))
    have pos := con.1.card_pos
    obtain ⟨t,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    rw [eq]
    exact single t

end
end WeakSakuma.Terminal.Skeleton
end
