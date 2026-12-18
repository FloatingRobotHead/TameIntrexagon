module

public import SweepThresholdOrder

@[expose] public section

/-! The first vertex is outside the rear section. Cutting the circle
there forces every point of the intervening rear arc to stay in J. -/
namespace Tame.Ray.Box.Mixed
open Set
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

theorem FixedArm.rear (arm : FixedArm A E rev x y) {u : Fin 6 → ℝ}
    (ord : if rev then StrictMono u ∧ u 5 < u 0+1 else StrictAnti u ∧ u 0 < u 5+1)
    (head : K.curve (u 0) ∈ A.I) (w : K.curve (u 2) ∈ A.J) (z : K.curve (u 3) ∈ A.J) :
    ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J := by
  have off := A.pin.left.outside A.pin.right arm.distinct head
  have hp := listed_closed A.pin.listed
  split at ord
  · obtain ⟨inc,span⟩ := ord
    exact A.pin.right.in_turn hp off w z
      ⟨inc (by decide),(inc (by decide : (2:Fin 6) < 5)).trans span⟩
      ⟨inc (by decide),(inc (by decide : (3:Fin 6) < 5)).trans span⟩
  obtain ⟨dec,span⟩ := ord
  have off' : K.curve (u 0-1) ∉ A.J := by
    rwa [show K.curve (u 0-1) = K.curve (u 0) by simpa using (K.periodic (u 0-1)).symm]
  apply A.pin.right.in_turn hp off' w z
  · rw [sub_add_cancel]
    exact ⟨by linarith only [span,dec (show (2:Fin 6) < 5 by decide)],dec (by decide)⟩
  rw [sub_add_cancel]
  exact ⟨by linarith only [span,dec (show (3:Fin 6) < 5 by decide)],dec (by decide)⟩

end
end Tame.Ray.Box.Mixed
