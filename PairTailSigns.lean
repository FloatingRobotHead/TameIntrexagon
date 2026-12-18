module

public import SweepSequence

@[expose] public section

/-! The active position of the second record identifies the other
contact as a point with a planar neighborhood. -/
namespace Tame.Ray.Box.Mixed.Sweep
open ScaleArray.Sweep ConeTest
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool} {t y : ℝ} {p z : (A.test m n k).S}

theorem Sample.solo_signs (h : Sample A E rev t y p z) :
    (Access K E (-1) (reading A rev p z).V ∧ (reading A rev p z).G ∉ K.activeImage A.P) ∨
    (Access K E 1 (reading A rev p z).G ∧ (reading A rev p z).V ∉ K.activeImage A.P) := by
  have ne : sweepAxis (!rev) ≠ sweepAxis rev := by cases rev <;> decide
  rcases h.single with ⟨red,_,solo⟩|⟨blue,solo⟩
  · refine Or.inl ⟨(access_hit (!rev) z).mpr red,?_⟩
    have inactive := mt (solo (sweepAxis rev)).mp ne.symm
    cases rev <;> exact inactive
  refine Or.inr ⟨(access_hit rev z).mpr blue,?_⟩
  have inactive := mt (solo (sweepAxis (!rev))).mp ne
  cases rev <;> exact inactive

end Tame.Ray.Box.Mixed.Sweep
