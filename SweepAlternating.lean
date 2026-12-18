module

public import SweepSolo
public import SweepFiber

@[expose] public section

/-! Pair the first mixed point with the farther record, then transfer the
angular restrictions back to that record. -/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology ConeTest Mixed.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {m : ℕ}

theorem alternating_solo (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ready : A.Ready m) (splice : A.Spliced) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (t y : ℝ) (p z : (A.test m n k).S),
      Alternating A E rev t y p z → A.SoloRecord E rev z := by
  filter_upwards [mix.sweep_restrict no ready n,mix.sweep_solo no ready n] with k bounds only
  intro t y p z a
  obtain ⟨q,bq,rq,mq,_,_,keep,blue⟩ := splice E rev z p a.base.symm
  have hq : (A.test m n k).base q ∈ connectedComponent (A.b (cell m n k)) := bq.symm ▸ a.last
  have before : A.mark q rev < A.mark q (!rev) := by
    rw [rq,mq,← a.station]
    exact a.before
  have bound := bounds.above q hq before ((blue 1).mpr a.positive)
  refine only z a.last a.after ?_ a.danger
  rw [sweepNonneg,Bool.not_not] at bound ⊢
  exact fun i hi si => bound i hi ((keep i hi _).mpr si)

end
end Tame.Ray.Box.MixedEnds
