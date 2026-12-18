module
public import PieceCells

/-!
# One triangle as a piece

The edge numbering records each side by its two vertex labels. On a
single triangle the boundary consists of all three sides, and every
vertex misses at least one of these sides.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

theorem single_boundary (t : Fin S.sk.f) : S.sk.faceBoundary {t} = S.sk.sidesOf t := by
  ext i
  by_cases h : i ∈ S.sk.sidesOf t <;> simp [Skeleton.faceBoundary,Finset.filter_singleton,h]

private theorem side_pair {e : Fin S.sk.e} {u v : Fin S.sk.v} (h : S.sk.Ends e u v) :
    (S.E e).val = {S.v u,S.v v} ∧ S.v u ≠ S.v v := by
  have diff := S.v.injective.ne (S.nerve.distinct e)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by ext; simp [S.ends],diff⟩
  exact ⟨by ext; simp [S.ends,or_comm],diff.symm⟩

theorem single_regular (t : Fin S.sk.f) : S.regular {t} := by
  intro w
  rw [S.single_boundary]
  obtain ⟨u,v,z,i,j,k⟩ := S.tri t
  obtain ⟨hi,uv⟩ := S.side_pair i
  obtain ⟨hj,vz⟩ := S.side_pair j
  obtain ⟨hk,zu⟩ := S.side_pair k
  have missing : ∃ e ∈ S.sk.sidesOf t, w ∉ (S.E e).val := by
    by_cases a : w = S.v u
    · exact ⟨S.sk.j t,by simp [Skeleton.sidesOf],by simp [hj,a,uv,zu.symm]⟩
    by_cases b : w = S.v v
    · exact ⟨S.sk.k t,by simp [Skeleton.sidesOf],by simp [hk,b,vz,uv.symm]⟩
    exact ⟨S.sk.i t,by simp [Skeleton.sidesOf],by simp [hi,a,b]⟩
  obtain ⟨e,he,off⟩ := missing
  have sub : ((S.sk.sidesOf t).filter fun i => w ∈ (S.E i).val) ⊂ S.sk.sidesOf t :=
    ⟨Finset.filter_subset _ _,fun h => off (Finset.mem_filter.mp (h he)).2⟩
  have small := Finset.card_lt_card sub
  have lt : (S.sk.sidesOf t).card ≤ 3 := Finset.card_le_three
  omega

theorem single_cells (t : Fin S.sk.f) {a b c : V} (labels : (S.T t).val = {a,b,c}) :
    S.cells {t} = face a b c := by
  ext s
  simp [cells,face,labels]

theorem cell_single (t : Fin S.sk.f) :
    S.regular {t} ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.cells {t} = face a b c ∧ S.border {t} = rimCells a b c := by
  obtain ⟨u,v,z,i,j,k⟩ := S.tri t
  obtain ⟨hi,uv⟩ := S.side_pair i
  obtain ⟨hj,vz⟩ := S.side_pair j
  obtain ⟨hk,zu⟩ := S.side_pair k
  have labels : (S.T t).val = {S.v u,S.v v,S.v z} := by
    have a := (S.sides (S.sk.i t) t).mp (by simp [Skeleton.sidesOf])
    have b := (S.sides (S.sk.j t) t).mp (by simp [Skeleton.sidesOf])
    rw [hi] at a
    rw [hj] at b
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at a b ⊢
      exact ⟨a.1,b⟩
    rw [(S.T t).property.1,Finset.card_eq_three.mpr ⟨_,_,_,uv,zu.symm,vz,rfl⟩]
  refine ⟨S.single_regular t,S.v u,S.v v,S.v z,uv,zu.symm,vz,labels,S.single_cells t labels,?_⟩
  unfold border
  rw [S.single_boundary]
  ext s
  simp only [lines,mem_setOf_eq,Skeleton.sidesOf,Finset.mem_insert,Finset.mem_singleton,
    or_and_right,exists_or,exists_eq_left,hi,hj,hk,Finset.coe_insert,Finset.coe_singleton,
    rimCells,line,mem_union]
  rw [Set.pair_comm (S.v z) (S.v u)]
  tauto

end
end WeakSakuma.Terminal.Numbered
end
