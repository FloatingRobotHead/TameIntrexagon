module

public import MixedDirected
public import LateMixed

@[expose] public section

/-! Fix one increasing interval of length less than one, read in the
mixed direction, between the two closed sections. Its endpoints are
the last point in the first section and the first point in the second. -/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

namespace Mixed
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

def height (K : Knot) {P : Set Space} (E : PlaneEquation P) (rev : Bool) (t : ℝ) : ℝ :=
  E.H (K.curve (orientTime rev t)) - E.d

structure FixedArm (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (x y : ℝ) : Prop where
  gap : Gap (height K E rev) x y
  short : y < x+1
  first : K.curve (orientTime rev x) ∈ A.I
  last : K.curve (orientTime rev y) ∈ A.J
  outside : ∀ t ∈ Ioo x y, K.curve (orientTime rev t) ∉ A.I ∧ K.curve (orientTime rev t) ∉ A.J
  distinct : A.I ≠ A.J

@[simp] theorem orientTime_twice (r : Bool) (t : ℝ) :
    orientTime r (orientTime r t) = t := by cases r <;> simp [orientTime]

theorem orientTime_between {r : Bool} {a b t : ℝ}
    (h : t ∈ Ioo (orientTime r a) (orientTime r b)) : orientTime r t ∈ uIoo a b := by
  cases r
  · rw [uIoo_of_lt (show a < b from h.1.trans h.2)]
    exact h
  simp only [orientTime,if_true,mem_Ioo] at h ⊢
  rw [uIoo_of_gt (by linarith : b < a)]
  exact ⟨by linarith, by linarith⟩

theorem oriented_turn {p : Fin 5 → ℝ} (ord : ArmTurn rev p) :
    orientTime rev (p 0) < orientTime rev (p 1) ∧
    orientTime rev (p 1) < orientTime rev (p 2) ∧
    orientTime rev (p 2) < orientTime rev (p 0) + 1 := by
  cases rev
  · exact ord
  simp only [orientTime,if_true,ArmTurn] at ord ⊢
  exact ⟨neg_lt_neg ord.2.1,neg_lt_neg ord.1,by linarith [ord.2.2]⟩

theorem FixedArm.of_turn (mix : MixedEnds A E rev) {p : Fin 5 → ℝ}
    (hi : K.curve (p 0) ∈ A.I) (hj : K.curve (p 2) ∈ A.J) (ord : ArmTurn rev p) :
    ∃ x y, FixedArm A E rev x y := by
  have turn : if rev then p 2 < p 0 ∧ p 0 < p 2+1 else p 0 < p 2 ∧ p 2 < p 0+1 := by
    cases rev <;> exact ⟨ord.1.trans ord.2.1,ord.2.2⟩
  obtain ⟨a,b,bounds,front,rear,open_gap,gap⟩ :=
    gap_on_arm (listed_closed A.pin.listed) E A.pin.left A.pin.right mix.distinct rev
      mix.initial_only (mix.final_only rev) hi hj turn
  refine ⟨_,_,gap,?_,?_,?_,fun _ h => open_gap _ (orientTime_between h),mix.distinct⟩
  · have lt := gap.lt
    have len := (oriented_turn ord).2.2
    cases rev <;> simp only [orientTime,Bool.false_eq_true,↓reduceIte] at lt len ⊢ <;>
      rcases bounds with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> linarith
  · rw [orientTime_twice]
    exact front _ right_mem_uIcc
  rw [orientTime_twice]
  exact rear _ left_mem_uIcc

end Mixed

theorem MixedEnds.fixed_arm {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) :
    ∃ x y, Mixed.FixedArm A E rev x y := by
  obtain ⟨m,ready⟩ := A.ready.exists
  obtain ⟨p,j,c⟩ := mix.negative no ready 0
  exact Mixed.FixedArm.of_turn mix c.sample.first c.sample.last c.sample.turn

end
end Tame.Ray.Box
