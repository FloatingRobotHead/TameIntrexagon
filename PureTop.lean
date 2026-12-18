module
public import ChartPatch
public import TetraStar

/-!
# Every simplex of the terminal level extends to a tetrahedron

All faces on at most three vertices project into finitely many affine
planes. The projection of an interior neighborhood contains an open set.
Interior points are dense at the old and new parts of the boundary alike.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Tower
noncomputable section

theorem pair_cover {V : Type} [Fintype V] (S : Set V) (i : V) (le : S.ncard ≤ 2) :
    ∃ j k : V, S ⊆ {j,k} := by
  have : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 := by omega
  rcases this with h|h|h
  · have empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (Set.ncard_pos (toFinite S)).mpr (by omega))
    rw [empty]
    exact ⟨i,i,empty_subset _⟩
  · obtain ⟨j,rfl⟩ := Set.ncard_eq_one.mp h
    exact ⟨j,j,by simp⟩
  obtain ⟨j,k,_,eq⟩ := Set.ncard_eq_two.mp h
  exact ⟨j,k,eq.subset⟩

theorem triple_cover {V : Type} [Fintype V] (S : Set V) (i : V) (le : S.ncard ≤ 3) :
    ∃ a b c : V, S ⊆ {a,b,c} := by
  rcases le.eq_or_lt with h|h
  · obtain ⟨a,b,c,_,_,_,eq⟩ := Set.ncard_eq_three.mp h
    exact ⟨a,b,c,eq.subset⟩
  obtain ⟨a,b,ab⟩ := pair_cover S i (by omega)
  exact ⟨i,a,b,ab.trans (subset_insert _ _)⟩

theorem plane_triple {V : Type} [Fintype V] (v : V → R3) (a b c : V) :
    ∃ p : PlaneTest, ∀ u : V → ℝ, (∑ j, u j) = 1 → {j | u j ≠ 0} ⊆ {a,b,c} →
      p.eval (∑ j, u j • v j) = 0 := by
  obtain ⟨p,h⟩ := PlaneTest.contains (v a) (v b - v a) (v c - v a)
  have on : ∀ j ∈ ({a,b,c} : Set V), p.L (v j) = p.c := by
    rintro j (rfl|rfl|eq)
    · exact sub_eq_zero.mp (show p.eval (v j) = 0 by simpa using h 0 0)
    · exact sub_eq_zero.mp (show p.eval (v j) = 0 by simpa using h 1 0)
    · obtain rfl : j = c := eq
      exact sub_eq_zero.mp (show p.eval (v j) = 0 by simpa using h 0 1)
  refine ⟨p,fun u total sub => ?_⟩
  rw [PlaneTest.eval,map_sum,sub_eq_zero]
  calc
    _ = ∑ j, u j * p.c := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases z : u j = 0
      · simp [z]
      rw [map_smul,smul_eq_mul,on j (sub z)]
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {m : ℤ} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  {H : P.Rise f} (D : H.Triangulation)

theorem support_eq (x : H.B.X) : {i | x ∈ D.star i} = {i | (D.e.symm x).val i ≠ 0} :=
  Set.ext (D.in_star_iff x)

theorem pure (cf : Continuous F) (ad : P.Adapted m) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (x : H.B.X) : ∃ y : H.B.X, (∀ i, x ∈ D.star i → y ∈ D.star i) ∧
      {i | y ∈ D.star i}.ncard = 4 := by
  classical
  obtain ⟨v,aff⟩ := (D.project_cells cf ad).1
  choose p planes using fun t : D.V × D.V × D.V => plane_triple v t.1 t.2.1 t.2.2
  obtain ⟨y,xy,inside⟩ := H.interior_near charts (D.stars_near x)
  obtain ⟨_,off,z,yz,rfl⟩ := (PlaneTest.avoid (finite_range p)).inter_nhds_nonempty
    (D.projected_stars cf inside)
  refine ⟨z,fun i hi => yz i (xy i hi),?_⟩
  rw [D.support_eq]
  refine (D.dim _).eq_of_not_lt fun lt => ?_
  obtain ⟨i,_⟩ := D.K.star_exists D.e z
  obtain ⟨a,b,c,sub⟩ := triple_cover _ i (Nat.le_of_lt_succ lt)
  apply off (p (a,b,c)) (mem_range_self _)
  have eq := aff (D.e.symm z)
  rw [D.e.apply_symm_apply] at eq
  rw [Function.comp_apply,eq]
  exact planes _ _ (D.K.total _ (D.e.symm z).property) sub

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
