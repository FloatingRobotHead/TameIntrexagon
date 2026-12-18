module

public import Tame.Identified
public import Tame.SupportRecord
public import Tame.SignedSlide

@[expose] public section

/-!
# From signed columns to supporting planes

At three two-sided vertices every cofactor sign is available. The signs
need only occur in arbitrarily small neighborhoods of the three times.
-/
namespace Tame.Lift.Record
open Model
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- The three minors give a dependence with every required sign
available on the curve. -/
theorem dependence_of_twoSided (sec : Sectors (changed p b d v w))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : R.TwoSided i) (hj : R.TwoSided j) (hk : R.TwoSided k) :
    ∃ (sg : Fin 6 → ℝ) (D : Dependence (changed p b d v w) sg i j k),
      ∀ r, D.height r ≠ 0 → R.Offers r (sg r) := by
  obtain ⟨sg, _, ⟨D⟩⟩ := choose_signs sec ij ik jk (fun _ => 0)
  refine ⟨sg, D, ?_⟩
  intro r ne
  by_cases ri : r = i
  · subst r
    exact R.either_sign hi D.su
  by_cases rj : r = j
  · subst r
    exact R.either_sign hj D.sv
  by_cases rk : r = k
  · subst r
    exact R.either_sign hk D.sw
  exact (ne (D.support r ri rj rk)).elim

private theorem same_line {i j x y : Fin 6} (xy : x ≠ y)
    (base : R.P x - R.P i ∈ R.Axis i j) (dir : R.P y - R.P x ∈ R.Axis i j) :
    R.lineSection x y = R.lineSection i j := by
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp dir
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    exact xy (R.injective (sub_eq_zero.mp e.symm).symm)
  have axes : R.Axis i j = R.Axis x y :=
    Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 a ne,e⟩
  ext X
  simp only [lineSection,Set.mem_setOf,← axes]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using (R.Axis i j).add_mem h base
  · intro h
    simpa only [sub_sub_sub_cancel_right] using (R.Axis i j).sub_mem h base

/-- Select the two fixed points whose separation may need protection
when sliding. The third fixed point is in a different component from each. -/
theorem separated_fixed (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ HasTrefoilHexagon K) :
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      D.height i = 0 ∧ D.height j = 0 ∧ D.height k = 0 ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
        connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
        connectedComponentIn (R.lineSection i j) (R.P j) := by
  have card : 2 < ({u,y,z} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h : ({u,y,z} : Finset (Fin 6)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hk
  have zi := D.support i hi.1 hi.2.1 hi.2.2
  have zj := D.support j hj.1 hj.2.1 hj.2.2
  have zk := D.support k hk.1 hk.2.1 hk.2.2
  have fail := R.fixed_collinear model hb hd D sides no zi zj zk
  have span := R.spanExchange hb hd sec rank i j k u ij ik hi.1 jk hj.1 hk.1 fail
  have mk := R.on_axis_of_failure span fail
  have mj : R.P j - R.P i ∈ R.Axis i j := Submodule.subset_span (by simp)
  let C (r) := connectedComponentIn (R.lineSection i j) (R.P r)
  have separate : ¬ (C i = C j ∧ C i = C k) := sep i j k ij ik jk mk
  by_cases ki : C k = C i
  · have ji : C j ≠ C i := fun h => separate ⟨h.symm,ki.symm⟩
    refine ⟨i,k,j,ik,ij,jk.symm,zi,zk,zj,?_⟩
    rw [R.same_line ik (by simp) mk]
    exact ⟨ji,fun e => ji (e.trans ki)⟩
  by_cases kj : C k = C j
  · have dir : R.P k - R.P j ∈ R.Axis i j := by
      simpa only [sub_sub_sub_cancel_right] using (R.Axis i j).sub_mem mk mj
    refine ⟨j,k,i,jk,ij.symm,ik.symm,zj,zk,zi,?_⟩
    rw [R.same_line jk mj dir]
    exact ⟨fun e => ki (kj.trans e.symm),Ne.symm ki⟩
  exact ⟨i,j,k,ij,ik,jk,zi,zj,zk,ki,kj⟩

/-- The geometric separation of straight components allows the fixed
vertices to be relabeled so the sliding argument applies. -/
theorem signed_columns_of_no_triple (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) : HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk,isolated⟩ :=
    R.separated_fixed model hb hd sec rank sep D sides no
  exact no (R.signed_columns model hb hd sec rank D sides ij ik jk hi hj hk isolated)

/-- For a rank-two record with the straight-component separation
property, three two-sided vertices would give an inscribed trefoil. -/
theorem atMostTwoSided (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    (no : ¬ HasTrefoilHexagon K) : R.AtMostTwoSided := by
  intro i j k ij ik jk hi hj hk
  obtain ⟨sg,D,sides⟩ := R.dependence_of_twoSided sec ij ik jk hi hj hk
  exact no (R.signed_columns_of_no_triple (model_trefoil hb hd sec) hb.ne' hd.ne'
    sec rank sep D sides)

end
end Tame.Lift.Record
