module
public import PieceCells

/-!
# Intersections of disjoint collections of triangles

Two distinct triangles meet in at most two vertices. A shared pair of
vertices indexes an edge of both collections. A shared singleton also
lies on such an edge when the common vertices are exactly the endpoints
of the common edges.
-/

@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem face_vertex_used {A : Finset (Fin S.sk.f)} {t : Fin S.sk.f}
    (ht : t ∈ A) {v : V} (hv : v ∈ (S.T t).val) :
    S.v.symm v ∈ S.sk.usedVertices A := by
  have lt : ({v} : Finset V).card < (S.T t).val.card := by
    rw [Finset.card_singleton,(S.T t).property.1]
    decide
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have nw : w ≠ v := by simpa using ne
  have inc : ({w,v} : Finset V) ⊆ (S.T t).val := by
    simp [Finset.insert_subset_iff,hw,hv]
  obtain ⟨x,hx⟩ := (S.T t).property.2
  let p : Overlap U 2 := ⟨{w,v},Finset.card_pair nw,x,fun i hi => hx i (inc hi)⟩
  obtain ⟨i,eq⟩ := S.E.surjective p
  have mem : i ∈ S.sk.usedEdges A :=
    Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (by rw [eq]; exact inc)⟩
  have vert : v ∈ (S.E i).val := by rw [eq]; simp [p]
  refine Finset.mem_biUnion.mpr ⟨i,mem,?_⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using
    (S.ends i v).mp vert

theorem used_edge_cell {A : Finset (Fin S.sk.f)} {i : Fin S.sk.e}
    (hi : i ∈ S.sk.usedEdges A) {s : Set V} (ne : s.Nonempty)
    (sub : s ⊆ (↑(S.E i).val : Set V)) : s ∈ S.cells A := by
  obtain ⟨t,ht,side⟩ := Finset.mem_biUnion.mp hi
  exact ⟨ne,t,ht,fun _ h => (S.sides i t).mp side (sub h)⟩

theorem cells_inter {L R : Finset (Fin S.sk.f)} (dis : Disjoint L R)
    (verts : S.sk.usedVertices L ∩ S.sk.usedVertices R =
      (S.sk.usedEdges L ∩ S.sk.usedEdges R).biUnion (fun e => {S.sk.left e,S.sk.right e})) :
    S.cells L ∩ S.cells R = S.lines (S.sk.usedEdges L ∩ S.sk.usedEdges R) := by
  ext s
  constructor
  · rintro ⟨⟨ne,t,ht,st⟩,_,u,hu,su⟩
    let A := (S.T t).val ∩ (S.T u).val
    have l : A ⊆ (S.T t).val := Finset.inter_subset_left
    have r : A ⊆ (S.T u).val := Finset.inter_subset_right
    have sub : s ⊆ (↑A : Set V) := fun _ h => Finset.mem_inter.mpr ⟨st h,su h⟩
    have lt : A.card < 3 := by
      by_contra! le
      have et := Finset.eq_of_subset_of_card_le l ((S.T t).property.1.trans_le le)
      have eu := Finset.eq_of_subset_of_card_le r ((S.T u).property.1.trans_le le)
      have eq := S.T.injective (Subtype.ext (et.symm.trans eu))
      exact Finset.disjoint_left.mp dis ht (eq.symm ▸ hu)
    refine ⟨ne,?_⟩
    by_cases two : A.card = 2
    · obtain ⟨x,hx⟩ := (S.T t).property.2
      let p : Overlap U 2 := ⟨A,two,x,fun j hj => hx j (l hj)⟩
      obtain ⟨i,eq⟩ := S.E.surjective p
      refine ⟨i,Finset.mem_inter.mpr ⟨?_,?_⟩,by rw [eq]; exact sub⟩
      · exact Finset.mem_biUnion.mpr ⟨t,ht,(S.sides i t).mpr (by rw [eq]; exact l)⟩
      exact Finset.mem_biUnion.mpr ⟨u,hu,(S.sides i u).mpr (by rw [eq]; exact r)⟩
    obtain ⟨v,hv⟩ := ne
    have pos : 0 < A.card := Finset.card_pos.mpr ⟨v,sub hv⟩
    have eq : ({v} : Finset V) = A := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (sub hv)) (by rw [Finset.card_singleton]; omega)
    have both : S.v.symm v ∈ S.sk.usedVertices L ∩ S.sk.usedVertices R :=
      Finset.mem_inter.mpr ⟨S.face_vertex_used ht (st hv),S.face_vertex_used hu (su hv)⟩
    rw [verts] at both
    obtain ⟨i,common,endpoint⟩ := Finset.mem_biUnion.mp both
    have contains : v ∈ (S.E i).val := by
      apply (S.ends i v).mpr
      simpa only [Finset.mem_insert,Finset.mem_singleton,Equiv.symm_apply_eq] using endpoint
    refine ⟨i,common,?_⟩
    intro j hj
    have h : j ∈ A := sub hj
    rw [← eq,Finset.mem_singleton] at h
    exact h.symm ▸ contains
  rintro ⟨ne,i,h,sub⟩
  obtain ⟨l,r⟩ := Finset.mem_inter.mp h
  exact ⟨S.used_edge_cell l ne sub,S.used_edge_cell r ne sub⟩

end
end WeakSakuma.Terminal.Numbered
end
