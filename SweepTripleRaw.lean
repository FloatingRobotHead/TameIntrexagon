module

public import SweepTripleRow
public import SweepDistanceBounds

@[expose] public section

/-!
# The alternating triple on a diagonal of raw tests

The first record supplies P. The second supplies V and G. They have the
same four spatial vertices and the same intermediate raw station. These
two equalities suffice to compare all three stations in a single frame.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

def reading (rev : Bool) (p z : (A.test m n k).S) : Triple :=
  let B := ((A.test m n k).base z).val
  let s := stationFactor (A.R 0).c (B 0) (B 2)
  ⟨B 0,B 2,B 3,hit K (A.clock6 p) rev,hit K (A.clock6 z) (!rev),hit K (A.clock6 z) rev,
    s (A.mark p rev),s (A.mark z (!rev)),s (A.mark z rev)⟩

theorem valid_reading (rev : Bool) (p z : (A.test m n k).S) {d : ℝ}
    (long : let B := ((A.test m n k).base z).val
            d ≤ ‖longitudinal (B 0) (B 2) (B 3) (A.p m)‖)
    (ok : accurate A m n k)
    (base : (A.test m n k).base p = (A.test m n k).base z)
    (station : A.mark p (!rev) = A.mark z (!rev))
    (before : A.mark p rev < A.mark p (!rev))
    (after : A.mark z (!rev) < A.mark z rev) :
    Valid K (A.p m) rev d A.margin A.upper (A.μ m n) (reading A rev p z) := by
  have shared : frame K (A.clock6 z) = frame K (A.clock6 p) := by
    rw [frame_base,frame_base,base]
  have model := common_frame (ok p rev) (ok z (!rev)) (ok z rev) shared shared
  rw [frame_base,base] at model
  have start := factor_bound A p rev
  have left := factor_gap A p rev before
  have right := factor_gap A z (!rev) (by simpa only [Bool.not_not] using after)
  rw [base] at start
  rw [base,station] at left
  simp only [Bool.not_not] at right
  refine ⟨?_,?_,?_,long,start.1,left,right,(factor_bound A z rev).2,model⟩
  · exact ⟨A.clock6 z 0,rfl⟩
  · exact ⟨A.clock6 z 3,rfl⟩
  · exact ⟨A.clock6 z 4,rfl⟩

/-- The subsequence is chosen only after all witnesses in all rows.
The hypothesis `accurate` can be included in the row choice by `row_accurate`. -/
theorem diagonal_limit (rev : Bool) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, accurate A m n (k n) ∧
        (A.test m n (k n)).base (p n) = (A.test m n (k n)).base (z n) ∧
        A.mark (p n) (!rev) = A.mark (z n) (!rev) ∧
        A.mark (p n) rev < A.mark (p n) (!rev) ∧ A.mark (z n) (!rev) < A.mark (z n) rev) →
      Nonempty (Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n))) := by
  obtain ⟨d,hd,long⟩ := longitudinal_bound A
  filter_upwards [long] with m hm k p z valid
  refine extract (u := A.upper) (knot_compact K) hd A.margin_pos
    (fun n => (A.sizes m n).2.2.1) (A.μ_zero m) ?_
  intro n
  obtain ⟨ok,base,station,before,after⟩ := valid n
  exact valid_reading A rev (p n) (z n) (hm n (k n) (z n)) ok base station before after

end
end Tame.Ray.Box.ScaleArray.Sweep
