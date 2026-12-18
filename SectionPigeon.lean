module

public import ArrayEnds

@[expose] public section

/-!
# Five fitted labels cannot lie on two convex pieces of the knot

Separated triples bound the number of labels on each convex piece by
two. The argument counts labels, so it requires no extra injectivity
assumption on the chosen points.
-/
namespace Tame.Ray.Box
open Set

theorem five_no_cover {K : Knot} {t : Fin 6 → ℝ} (fit : HasFit K t)
    {I : Set Space} (h0 : K.curve (t 0) ∈ I) (h1 : K.curve (t 1) ∈ I)
    (h3 : K.curve (t 3) ∈ I) (h4 : K.curve (t 4) ∈ I)
    (h25 : K.curve (t 2) ∈ I ∨ K.curve (t 5) ∈ I)
    {S T : Set Space} (cs : Convex ℝ S) (ct : Convex ℝ T)
    (ss : S ⊆ range K.curve) (st : T ⊆ range K.curve) (cover : I ⊆ S ∪ T) : False := by
  obtain ⟨_,_,_,_,_,f⟩ := fit
  let X := K.curve ∘ t
  have few (U : Set Space) (cu : Convex ℝ U) (su : U ⊆ range K.curve) :
      (X ⁻¹' U).ncard ≤ 2 := by
    by_contra! h
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := (two_lt_ncard_iff (toFinite _)).mp h
    exact f.separated i j k ij ik jk ⟨(cu.segment_subset hi hj).trans su,
      (cu.segment_subset hi hk).trans su,(cu.segment_subset hj hk).trans su⟩
  have small : (X ⁻¹' I).ncard ≤ 4 :=
    (ncard_le_ncard (preimage_mono (f := X) cover)).trans
      ((ncard_union_le (X ⁻¹' S) (X ⁻¹' T)).trans (Nat.add_le_add (few S cs ss) (few T ct st)))
  obtain ⟨i,hi,mem⟩ : ∃ i : Fin 6, (i = 2 ∨ i = 5) ∧ X i ∈ I :=
    h25.elim (fun h => ⟨2,.inl rfl,h⟩) (fun h => ⟨5,.inr rfl,h⟩)
  let A : Finset (Fin 6) := {0,1,3,4,i}
  have count : A.card = 5 := by unfold A; rcases hi with rfl|rfl <;> decide
  have sub : (↑A : Set (Fin 6)) ⊆ X ⁻¹' I := by
    intro k hk
    simp only [Finset.mem_coe,A,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h3
    · exact h4
    exact mem
  have bad := (ncard_le_ncard sub).trans small
  rw [ncard_coe_finset,count] at bad
  contradiction

end Tame.Ray.Box
