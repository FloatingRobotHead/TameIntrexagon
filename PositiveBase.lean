module

public import MixedBracket
public import SweepConeDef

@[expose] public section

/-!
# Excluding negative ordinary coordinates over a positive mixed hit

If the mixed hit is nearer and admits a positive departure, every
column other than its own axis must be nonnegative. This conclusion
transfers to all records with the same four frame vertices and the same
ordinary hit, regardless of the new distance of the mixed hit.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {m n k : ℕ}

theorem side_iff_access (D : ConeTest K) {P : Set Space} (F : PlaneEquation P)
    (z : D.S) (i : Fin 6) (s : ℝ) :
    D.side F.H F.d z.val i s ↔ Access K F s (K.curve (D.time z.val i)) := by
  rw [access_curve]
  exact mem_closure_iff_frequently

theorem axis_iff_access (A : ScaleArray K L) (E : PlaneEquation A.P)
    (z : (A.test m n k).S) (b : Bool) (s : ℝ) :
    (A.test m n k).side E.H E.d z.val (sweepAxis b) s ↔ Access K E s (A.hitPoint b z) := by
  rw [side_iff_access]
  cases b <;> rfl

theorem shared_columns {z w : (A.test m n k).S}
    (base : (A.test m n k).base z = (A.test m n k).base w)
    (hit : A.hitPoint (!rev) z = A.hitPoint (!rev) w)
    (j : Fin 6) (ne : j ≠ sweepAxis rev) :
    K.curve ((A.test m n k).time z.val j) = K.curve ((A.test m n k).time w.val j) := by
  have frame := congrArg Subtype.val base
  cases rev <;> fin_cases j <;>
    first | exact (ne rfl).elim | exact hit | exact congrFun frame 0 | exact congrFun frame 1
          | exact congrFun frame 2 | exact congrFun frame 3

theorem sweep_transfer {z w : (A.test m n k).S}
    (base : (A.test m n k).base z = (A.test m n k).base w)
    (hit : A.hitPoint (!rev) z = A.hitPoint (!rev) w)
    (good : (A.test m n k).sweepNonneg E z (!rev)) :
    (A.test m n k).sweepNonneg E w (!rev) := by
  intro j ne bad
  apply good j ne
  rw [side_iff_access] at bad ⊢
  rw [shared_columns base hit j (by simpa using ne)]
  exact bad

theorem positive_nonneg (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      A.mark z rev < A.mark z (!rev) → Access K E 1 (A.hitPoint rev z) →
      (A.test m n k).sweepNonneg E z (!rev) := by
  filter_upwards [mix.no_neg_partner no ready n] with k rule z hz first pos
  have atAxis := (axis_iff_access A E z rev 1).mpr pos
  intro j ne bad
  rw [Bool.not_not] at ne
  cases rev
  · have lt : 0 < j := by change j ≠ 0 at ne; omega
    refine rule 0 j z ⟨hz,lt,?_,?_⟩ rfl first
    · simpa [sweepAxis,Model.orient] using atAxis
    · simpa only [neg_one_mul] using bad
  · have lt : j < 5 := by change j ≠ 5 at ne; omega
    refine rule j 5 z ⟨hz,lt,?_,?_⟩ rfl first
    · simpa only [neg_one_mul] using bad
    · simpa [sweepAxis,Model.orient] using atAxis

end
end Tame.Ray.Box.Mixed
