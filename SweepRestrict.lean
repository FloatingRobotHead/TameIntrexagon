module

public import SweepConeDef
public import LateRecords

@[expose] public section

/-!
# A positive mixed hit and its partners

At a base carrying a mixed hit with positive physical sign, every nearer
hit of the other color excludes the negative physical sign. If the mixed
hit itself is nearer, every column with negative entry in the other
coordinate is excluded. The second assertion applies the initial marker
test with both height and plane equation reversed.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {m : ℕ}

theorem ConeTest.sweep_turn {D : ConeTest K} {P : Set Space}
    {E : PlaneEquation P} {z : D.S} {rev : Bool}
    (red : D.sweepNonneg E z (!rev))
    (d : ¬ D.side E.H E.d z.val (sweepAxis rev) 1) :
    D.sweepNonneg E z rev := by
  rw [sweepNonneg, Bool.not_not] at red
  intro j _
  by_cases hit : j = sweepAxis rev
  · subst j
    have o : -Model.orient (sweepAxis rev) = 1 := by
      cases rev <;> simp [Model.orient, sweepAxis]
    rwa [o]
  exact red j hit

structure ScaleArray.SweepRestrict (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop where
  below : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z (!rev) < A.mark z rev →
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 →
    ¬ (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1)
  above : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z rev < A.mark z (!rev) →
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 →
    (A.test m n k).sweepNonneg E z (!rev)

namespace MixedEnds

variable (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) (ready : A.Ready m)
include mix no ready

/-- In the order beginning with the mixed color, its positive physical
sign and a second negative angular column would form an excluded pair. -/
private theorem negative_pair (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (-1) (-1) i j z →
      A.mark z rev < A.mark z (!rev) → firstLabel rev i j ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (-1) (-1)
    (fun _ z => A.mark z rev < A.mark z (!rev) → firstLabel rev i j ≠ 0)
  intro c ei ej
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  by_cases dir : v = rev
  case neg =>
    filter_upwards [c.station_gap_late st] with k gap earlier
    have lt := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    cases v <;> cases rev <;> first | exact (dir rfl).elim | exact (lt_asymm earlier lt).elim
  subst v
  filter_upwards with k _ h0
  have zero : firstLabel rev c.i c.j = 0 := by rwa [ei,ej]
  have s : FiveSample K A.I A.J E.flip rev (fiveTimes c.t rev) (firstLabel rev c.i c.j)
      (lastLabel rev c.i c.j) 1 (if firstLabel rev c.i c.j = 0 then 1 else -1) := by
    simpa only [ite_self,neg_neg,if_pos zero] using (c.sample rev ht o pen).flip
  exact s.block_start no (A.pin.right.outside A.pin.left mix.distinct.symm s.last) mix.initial

theorem sweep_restrict (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRestrict E rev m n k := by
  filter_upwards [mix.opposite_records no ready n,mix.negative_pair no ready n] with k opp neg
  constructor
  · intro z inside lt dh vh
    have signed : A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) 0 5 z := by
      refine ⟨inside,by decide,?_⟩
      cases rev
      · simpa [sweepAxis,Model.orient] using And.intro dh vh
      · simpa [sweepAxis,Model.orient] using And.intro vh dh
    have gap := (opp 0 5 z signed).2.1
    exact lt_asymm lt ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap)
  · intro z inside lt dh
    rw [sweepNonneg, Bool.not_not]
    intro j ne sj
    cases rev
    · have jpos : 0 < j := Fin.pos_of_ne_zero ne
      exact neg 0 j z ⟨inside,jpos,by simpa [sweepAxis,Model.orient] using dh,
        by simpa only [neg_one_mul] using sj⟩ lt rfl
    · have jlt : j < 5 := (show ∀ i : Fin 6, i ≠ 5 → i < 5 by decide) _ ne
      exact neg j 5 z ⟨inside,jlt,by simpa only [neg_one_mul] using sj,
        by simpa [sweepAxis,Model.orient] using dh⟩ lt rfl

end MixedEnds
end
end Tame.Ray.Box
