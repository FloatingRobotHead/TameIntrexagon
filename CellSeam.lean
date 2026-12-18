module
public import PieceCells

/-!
# The seam cut out by one or two sides of a numbered triangle

One side is the hypotenuse in a suitable ordering. For two sides,
the common vertex becomes the right angle. In both cases the other
two vertices are exactly the vertices of seam degree one.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Numbered
open Set Function Simplicial
open scoped Classical
noncomputable section
variable {V X : Type} {U : V → Set X} (S : Numbered U)

private theorem triangle_edge {t : Fin S.sk.f} {i : Fin S.sk.e}
    (hi : i ∈ S.sk.sidesOf t) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      (S.E i).val = {b,c} := by
  have sub := (S.sides i t).mp hi
  obtain ⟨b,c,bc,e⟩ := Finset.card_eq_two.mp (S.E i).property.1
  have miss : ¬ (S.T t).val ⊆ (S.E i).val := by
    intro inc
    have h := Finset.card_le_card inc
    rw [(S.T t).property.1,(S.E i).property.1] at h
    omega
  obtain ⟨a,at',ai⟩ := Finset.not_subset.mp miss
  simp only [e,Finset.mem_insert,Finset.mem_singleton,not_or] at ai
  refine ⟨a,b,c,ai.1,ai.2,bc,?_,e⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨at',e ▸ sub⟩
  rw [(S.T t).property.1,Finset.card_eq_three.mpr ⟨a,b,c,ai.1,ai.2,bc,rfl⟩]

private theorem single_seam {i : Fin S.sk.e} {a b c : V} (edge : (S.E i).val = {b,c}) :
    S.lines {i} = seamCells false a b c ∧ S.tips {i} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,edge]
  ext s
  have one (v : V) : (({i} : Finset _).filter fun k => v ∈ (S.E k).val).card = 1 ↔
      v = b ∨ v = c := by
    by_cases h : v = b ∨ v = c
    · simp [Finset.filter_singleton,edge,h]
    simp [Finset.filter_singleton,edge,h]
  simp only [tips,mem_setOf_eq,one,Simplicial.ends,mem_insert_iff,mem_singleton_iff]
  grind

private theorem pair_seam {i j : Fin S.sk.e} (ne : i ≠ j) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : (S.E i).val = {a,b}) (f : (S.E j).val = {a,c}) :
    S.lines {i,j} = seamCells true a b c ∧ S.tips {i,j} = Simplicial.ends b c := by
  constructor
  · ext s
    simp [lines,seamCells,line,e,f,and_or_left]
  ext s
  have one (v : V) : (({i,j} : Finset _).filter fun k => v ∈ (S.E k).val).card = 1 ↔
      v = b ∨ v = c := by
    by_cases va : v = a
    · subst v
      simp [Finset.filter_insert,Finset.filter_singleton,e,f,ne,ab,ac]
    by_cases vb : v = b
    · subst v
      simp [Finset.filter_insert,Finset.filter_singleton,e,f,ab.symm,bc]
    by_cases vc : v = c
    · subst v
      simp [Finset.filter_insert,Finset.filter_singleton,e,f,ac.symm,bc.symm]
    simp [Finset.filter_insert,Finset.filter_singleton,e,f,va,vb,vc]
  simp only [tips,mem_setOf_eq,one,Simplicial.ends,mem_insert_iff,mem_singleton_iff]
  grind

theorem cell_seam (J : Finset (Fin S.sk.e)) (t : Fin S.sk.f) (ne : J.Nonempty)
    (sub : J ⊆ S.sk.sidesOf t) (small : J.card ≤ 2) :
    ∃ (legs : Bool) (a b c : V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (S.T t).val = {a,b,c} ∧
      S.lines J = Simplicial.seamCells legs a b c ∧ S.tips J = Simplicial.ends b c := by
  have pos := Finset.card_pos.mpr ne
  rcases (show J.card = 1 ∨ J.card = 2 by omega) with h|h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨a,b,c,ab,ac,bc,tr,e⟩ := S.triangle_edge (sub (Finset.mem_singleton_self i))
    exact ⟨false,a,b,c,ab,ac,bc,tr,S.single_seam e⟩
  obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨a,b,c,ab,ac,bc,tr,e⟩ := S.triangle_edge (sub (Finset.mem_insert_self _ _))
  have inc := (S.sides j t).mp (sub (by simp))
  have hit : a ∈ (S.E j).val := by
    by_contra no
    have incl : (S.E j).val ⊆ (S.E i).val := by
      intro v hv
      have hv' := inc hv
      rw [tr,Finset.mem_insert] at hv'
      rw [e]
      exact hv'.resolve_left (fun h => no (h ▸ hv))
    have eq := Finset.eq_of_subset_of_card_le incl
      (by rw [(S.E i).property.1,(S.E j).property.1])
    exact ij (S.E.injective (Subtype.ext eq.symm))
  obtain ⟨d,ad,f⟩ : ∃ d, a ≠ d ∧ (S.E j).val = {a,d} := by
    obtain ⟨u,v,uv,g⟩ := Finset.card_eq_two.mp (S.E j).property.1
    rw [g,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|rfl
    · exact ⟨v,uv,g⟩
    exact ⟨u,uv.symm,g.trans (Finset.pair_comm _ _)⟩
  have inside : d ∈ (S.T t).val := inc (by simp [f])
  simp only [tr,Finset.mem_insert,Finset.mem_singleton,ad.symm, false_or] at inside
  rcases inside with rfl|rfl
  · refine ⟨true,d,c,a,bc,ab.symm,ac.symm,?_,S.pair_seam ij bc ab.symm ac.symm e
      (f.trans (Finset.pair_comm _ _))⟩
    rw [tr]
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  refine ⟨true,d,b,a,bc.symm,ac.symm,ab.symm,?_,S.pair_seam ij bc.symm ac.symm ab.symm
    (e.trans (Finset.pair_comm _ _)) (f.trans (Finset.pair_comm _ _))⟩
  rw [tr]
  ext k
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

end
end WeakSakuma.Terminal.Numbered
end
