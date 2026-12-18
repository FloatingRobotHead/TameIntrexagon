module

public import ConeReduction
public import PlanarReduction

@[expose] public section

/-!
# Five ordered times for a limiting pentagon

Reverse the cyclic traversal when the second station ratio is smaller,
using periodicity to keep all five times within one period.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

def armTimes : Fin 5 → ℝ :=
  if A.factor c.t (c.r false) < A.factor c.t (c.r true) then
    ![c.t 0,c.t 2,c.t 3,c.t 4,c.t 5]
  else ![c.t 0,c.t 5 - 1,c.t 4 - 1,c.t 3 - 1,c.t 2 - 1]

theorem arm_points :
    K.curve ∘ c.armTimes =
      if A.factor c.t (c.r false) < A.factor c.t (c.r true) then
        ![K.curve (c.t 0),K.curve (c.t 2),K.curve (c.t 3),K.curve (c.t 4),K.curve (c.t 5)]
      else ![K.curve (c.t 0),K.curve (c.t 5),K.curve (c.t 4),K.curve (c.t 3),K.curve (c.t 2)] := by
  have per (x : ℝ) : K.curve (x-1) = K.curve x := by simpa using (K.periodic (x-1)).symm
  unfold armTimes
  split <;> funext i <;> fin_cases i <;> first | rfl | exact per _

theorem arm_order (ind : c.independent) (pic : c.picture) :
    Triangle.FiveOrder c.armTimes := by
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := c.distinct_five pic ind
  unfold armTimes
  split
  · refine Or.inl ⟨?_,h₅⟩
    intro i j lt
    fin_cases i <;> fin_cases j <;> simp at lt ⊢ <;> linarith
  refine Or.inr ⟨?_,?_⟩
  · intro i j lt
    fin_cases i <;> fin_cases j <;> simp at lt ⊢ <;> linarith
  change c.t 0 < c.t 2 - 1 + 1
  simpa using h₀

theorem arm_plane (i : Fin 5) : E.H (K.curve (c.armTimes i)) = E.d := by
  have h : (K.curve ∘ c.armTimes) i ∈ A.P := by
    rw [c.arm_points]
    split <;> fin_cases i <;> exact c.on_plane _
  rw [E.plane] at h
  exact h

end
end Tame.Ray.Box.ScaleArray.Cluster
