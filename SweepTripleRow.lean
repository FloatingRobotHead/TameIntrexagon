module

public import SweepTripleExtract
public import PentagonLimit

@[expose] public section

/-!
# Uniform spatial errors on the actual recorded contacts

The estimate is simultaneous for all records in a test. The errors and
the closing front gap are chosen after the row parameters have been fixed.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem frame_base (z : (A.test m n k).S) :
    frame K (A.clock6 z) = ((A.test m n k).base z).val := by
  funext i
  exact six_frame K (A.test m n k).hw (A.test m n k).hs z.val.1 z.val.2.1 z.val.2.2.1 i

private theorem row_fitted (z : (A.test m n k).S) :
    fitted K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n) (A.clock6 z) (A.mark z)
      (fun i => (A.test m n k).E i z.val.1 (A.mark z i)) := by
  have h := ((A.control.marked (cell m n k)).reg.real _ z.property).fit
  obtain ⟨hp,hμ,hκ⟩ := A.params m n k
  have hc := (A.control.common (cell m n k)).2.2.2.1
  rw [← hc,← hp,← hμ,← hκ]
  exact h

def accurate (m n k : ℕ) : Prop :=
  ∀ z : (A.test m n k).S, ∀ b, close K (A.R 0).c (A.p m) (A.μ m n) (A.clock6 z) b (A.mark z b)

theorem row_accurate (m n : ℕ) : ∀ᶠ k in atTop, accurate A m n k := by
  obtain ⟨δ,hδ,fit⟩ := uniform_fit K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n)
    (lastStation K) (A.R 0).hc (A.sizes m n).2.2.1
  filter_upwards [A.gap_zero m n δ hδ,A.errors_zero m n hδ] with k gap_lt err
  intro z b
  let D := A.test m n k
  have bounds (i : Fin 6) : A.clock6 z i ∈ Icc (0 : ℝ) 3 := by
    unfold clock6 timesOf orderedTimes
    exact six_bounds D.ht _ _ _ _ _ _
  have bt : A.clock6 z ∈ Icc (0 : Clock) (fun _ => 3) :=
    ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  have gap : |A.clock6 z 1 - A.clock6 z 0| < δ := by
    change |z.val.1.1.1.val + (offset D.hw D.hs z.val.1 false).val - z.val.1.1.1.val| < δ
    rw [add_sub_cancel_left,abs_of_nonneg (offset D.hw D.hs z.val.1 false).property.1]
    exact gap_lt z
  have mem : A.mark z b ∈ Icc 0 (lastStation K) := (D.stationOf b z).property
  exact fit _ bt _ _ (row_fitted A z) gap b mem (err b z.val.1 _ mem)

end
end Tame.Ray.Box.ScaleArray.Sweep
