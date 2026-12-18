module

public import PairTailFinish

@[expose] public section

/-! Every sufficiently late diagonal in a persistent mixed arm now
has a collinear limiting frame. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

theorem Persistent.collinear (h : Persistent A E rev x y s t)
    (rate : A.Reciprocal) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Sample A E rev t y (p n) (z n)) →
      ∃ r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)),
        transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)} := by
  filter_upwards [h.straight_or_collinear no,rows h] with m split lift k p z sample
  rcases split k p z sample with straight|flat
  · obtain ⟨_,row⟩ := lift k p z sample
    exact (no (row.finish h.mixed rate straight)).elim
  exact flat

end
end Tame.Ray.Box.Mixed
