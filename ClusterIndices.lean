module

public import ClusterTimes

@[expose] public section

/-!
# Transporting the two active signs to the five lifted times

The two coalescing labels become the same index. The remaining labels
retain their physical orientation even when the traversal is reversed.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

def armIndex : Fin 6 → Fin 5 :=
  if A.factor c.t (c.r false) < A.factor c.t (c.r true) then ![1,0,3,2,0,4] else ![4,0,2,3,0,1]

theorem armIndex_ne (ij : c.i < c.j) (front : ¬ (c.i = 1 ∧ c.j = 4)) :
    c.armIndex c.i ≠ c.armIndex c.j := by
  unfold armIndex
  split
  · exact (by decide : ∀ i j : Fin 6, i < j → ¬ (i = 1 ∧ j = 4) →
      (![1,0,3,2,0,4] : Fin 6 → Fin 5) i ≠ ![1,0,3,2,0,4] j) c.i c.j ij front
  exact (by decide : ∀ i j : Fin 6, i < j → ¬ (i = 1 ∧ j = 4) →
    (![4,0,2,3,0,1] : Fin 6 → Fin 5) i ≠ ![4,0,2,3,0,1] j) c.i c.j ij front

theorem armIndex_rear (i : Fin 6) :
    c.armIndex i = 2 ∨ c.armIndex i = 3 ↔ i = 2 ∨ i = 3 := by
  unfold armIndex
  split <;> fin_cases i <;> decide

theorem armIndex_time (i : Fin 6) :
    c.armTimes (c.armIndex i) = c.t (modelToCyclic i) ∨
    c.armTimes (c.armIndex i) = c.t (modelToCyclic i) - 1 := by
  unfold armTimes armIndex
  split <;> fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl c.collapse.symm

private theorem shift {s : ℝ} {h : ℝ → Prop} (per : ∀ x, h x → h (x-1))
    (freq : ∃ᶠ x in 𝓝 s, h x) : ∃ᶠ x in 𝓝 (s-1), h x := by
  have lim : Tendsto (fun x : ℝ => x-1) (𝓝 s) (𝓝 (s-1)) :=
    (continuous_id.sub continuous_const).tendsto s
  exact lim.frequently (freq.mono per)

theorem armIndex_sign (i : Fin 6) {z : ℝ}
    (h : Displacement.upAt (fun t => (z * Model.orient i) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic i))) :
    ∃ᶠ x in 𝓝 (c.armTimes (c.armIndex i)),
      0 < z * (if c.armIndex i = 2 ∨ c.armIndex i = 3 then 1 else -1) * (E.H (K.curve x) - E.d) := by
  simp only [c.armIndex_rear]
  have freq : ∃ᶠ x in 𝓝 (c.t (modelToCyclic i)),
      0 < z * Model.orient i * (E.H (K.curve x) - E.d) := mem_closure_iff_frequently.mp h
  rcases c.armIndex_time i with e|e
  · rw [e]
    exact freq
  rw [e]
  refine shift ?_ freq
  intro x hx
  rw [show K.curve (x-1) = K.curve x by simpa using (K.periodic (x-1)).symm]
  exact hx

end
end Tame.Ray.Box.ScaleArray.Cluster
