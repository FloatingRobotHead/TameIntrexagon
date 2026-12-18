module
public import Piece

/-!
# Splitting a connected piece at a triangle with a free edge

Fix a triangle t containing a free edge. Among the nonempty sets of
other triangles whose only possible neighbor outside the set is t,
choose one with the smallest number of triangles. It is connected,
and any separation of its complement would disconnect the original
piece. The interface lies on the two remaining sides of t.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton) {A : Finset (Fin S.f)}

private theorem separate_at {t : Fin S.f} (ht : t ∈ A) (many : 1 < A.card) :
    ∃ L ⊆ A, t ∉ L ∧ S.dualConnected L ∧
      ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t := by
  classical
  let part (L : Finset (Fin S.f)) := L.Nonempty ∧ t ∉ L ∧
    ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t
  let choices := A.powerset.filter part
  have yes (L) : L ∈ choices ↔ L ⊆ A ∧ part L := by simp [choices]
  have start : A.erase t ∈ choices := by
    apply (yes _).mpr
    refine ⟨Finset.erase_subset _ _,?_,Finset.notMem_erase _ _,?_⟩
    · rw [← Finset.card_pos,Finset.card_erase_of_mem ht]
      omega
    intro _ _ _ v hv _ _
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
    exact Classical.byContradiction fun ne => b (Finset.mem_erase.mpr ⟨ne,a⟩)
  obtain ⟨L,hL,least⟩ := choices.exists_min_image Finset.card ⟨_,start⟩
  obtain ⟨sub,ne,off,border⟩ := (yes _).mp hL
  refine ⟨L,sub,off,⟨ne,?_⟩,border⟩
  intro C cn cl
  by_contra no
  apply (Finset.card_lt_card cl).not_ge
  apply least
  apply (yes _).mpr
  refine ⟨Finset.Subset.trans cl.1 sub,cn,fun h => off (cl.1 h),?_⟩
  intro i u hu v hv eu ev
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
  by_cases vl : v ∈ L
  · exact (no ⟨i,u,hu,v,Finset.mem_sdiff.mpr ⟨vl,b⟩,eu,ev⟩).elim
  exact border i u (cl.1 hu) v (Finset.mem_sdiff.mpr ⟨a,vl⟩) eu ev

private theorem connected_complement (conn : S.dualConnected A) {t : Fin S.f} (ht : t ∈ A)
    {L : Finset (Fin S.f)} (off : t ∉ L)
    (border : ∀ i u, u ∈ L → ∀ v ∈ A \ L, i ∈ S.sidesOf u → i ∈ S.sidesOf v → v = t) :
    S.dualConnected (A \ L) := by
  let R := A \ L
  have tr : t ∈ R := Finset.mem_sdiff.mpr ⟨ht,off⟩
  have away (C : Finset (Fin S.f)) (ne : C.Nonempty) (sub : C ⊂ R) (tc : t ∉ C) :
      ∃ i u, u ∈ C ∧ ∃ v ∈ R \ C, i ∈ S.sidesOf u ∧ i ∈ S.sidesOf v := by
    obtain ⟨i,u,cu,v,cv,eu,ev⟩ :=
      conn.2 C ne (Finset.ssubset_of_ssubset_of_subset sub Finset.sdiff_subset)
    obtain ⟨va,vc⟩ := Finset.mem_sdiff.mp cv
    have vl : v ∉ L := fun h => tc ((border i v h u (sub.1 cu) ev eu) ▸ cu)
    exact ⟨i,u,cu,v,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨va,vl⟩,vc⟩,eu,ev⟩
  refine ⟨⟨t,tr⟩,?_⟩
  intro C cn sub
  by_cases tc : t ∈ C
  · obtain ⟨i,u,hu,v,hv,eu,ev⟩ := away (R \ C) (Finset.sdiff_nonempty.mpr sub.2)
      (Finset.sdiff_ssubset sub.1 cn) (fun h => (Finset.mem_sdiff.mp h).2 tc)
    rw [Finset.sdiff_sdiff_eq_self sub.1] at hv
    exact ⟨i,v,hv,u,hu,ev,eu⟩
  exact away C cn sub tc

theorem split_piece_of_free (conn : S.dualConnected A) (free : S.free A) (many : 1 < A.card) :
    ∃ L R, L ∪ R = A ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
      ∃ t ∈ A, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2 := by
  obtain ⟨a,one⟩ := free
  obtain ⟨t,only⟩ := Finset.card_eq_one.mp one
  obtain ⟨ht,at'⟩ := Finset.mem_filter.mp
    (show t ∈ A.filter (fun u => a ∈ S.sidesOf u) by rw [only]; simp)
  obtain ⟨L,sub,off,left,border⟩ := S.separate_at ht many
  let R := A \ L
  have right : S.dualConnected R := S.connected_complement conn ht off border
  have proper : L ⊂ A := ⟨sub,fun h => off (h ht)⟩
  obtain ⟨i,u,hu,v,hv,eu,ev⟩ := conn.2 L left.1 proper
  have share : (S.usedEdges L ∩ S.usedEdges R).Nonempty :=
    ⟨i,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu,eu⟩,Finset.mem_biUnion.mpr ⟨v,hv,ev⟩⟩⟩
  have side : S.usedEdges L ∩ S.usedEdges R ⊆ S.sidesOf t := by
    intro e he
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp he
    obtain ⟨y,hy,ey⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨z,hz,ez⟩ := Finset.mem_biUnion.mp hr
    exact (border e y hy z hz ey ez) ▸ ez
  have no : a ∉ S.usedEdges L ∩ S.usedEdges R := by
    intro h
    obtain ⟨w,hw,ew⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1
    have mem : w ∈ A.filter (fun u => a ∈ S.sidesOf u) := Finset.mem_filter.mpr ⟨sub hw,ew⟩
    rw [only,Finset.mem_singleton] at mem
    exact off (mem ▸ hw)
  refine ⟨L,R,Finset.union_sdiff_of_subset sub,Finset.disjoint_sdiff,left,right,t,ht,share,side,?_⟩
  have bound : (S.sidesOf t).card ≤ 3 := Finset.card_le_three
  have lt := Finset.card_lt_card (show S.usedEdges L ∩ S.usedEdges R ⊂ S.sidesOf t from
    ⟨side,fun h => no (h at')⟩)
  omega

theorem split_piece (conn : S.dualConnected A) (free : S.free A)
    (_thin : S.thin A) (_distinct : S.Distinct) (many : 1 < A.card) :
    ∃ L R, L ∪ R = A ∧ Disjoint L R ∧ S.dualConnected L ∧ S.dualConnected R ∧
      ∃ t ∈ A, (S.usedEdges L ∩ S.usedEdges R).Nonempty ∧
        (S.usedEdges L ∩ S.usedEdges R) ⊆ S.sidesOf t ∧
        (S.usedEdges L ∩ S.usedEdges R).card ≤ 2 :=
  S.split_piece_of_free conn free many

end
end WeakSakuma.Terminal.Skeleton
end
