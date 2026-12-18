module

public import FullArcLimit
public import ArcRelift
public import SweepSeamCurve

@[expose] public section

/-! The two rear times undergo the same translation, so every point
between their limiting lifts lies on the original limiting rear segment. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 4 → ℝ} {q : Fin 6 → ℝ} {y : Fin 4 → ℝ}

theorem Track.segment_lift (h : Track A E a b rev m k z x q y) (ab : a < b) :
    ∀ t ∈ uIcc (y 0) (y 1), ∃ s ∈ Icc (q 3) (q 4), K.curve t = K.curve s := by
  let i : Fin 6 := if rev then 4 else 3
  let j : Fin 6 := if rev then 3 else 4
  have cq (r) := tendsto_pi_nhds.mp h.clock r
  have cy (r) := tendsto_pi_nhds.mp h.lifts r
  have eq : K.curve (y 0) = K.curve (q i) := by
    apply tendsto_nhds_unique ((K.continuous.tendsto _).comp (cy 0))
      (((K.continuous.tendsto _).comp (cq i)).congr ?_)
    intro n
    cases rev <;> exact (h.stage n).lifts.2.2.1.symm
  have gap : y 1-y 0 = q j-q i := by
    apply tendsto_nhds_unique ((cy 1).sub (cy 0)) (((cq j).sub (cq i)).congr ?_)
    intro n
    obtain ⟨e,f,_⟩ := (h.stage n).projected_lifts ab
    rw [← e,← f,add_sub_add_right_eq_sub]
    cases rev <;> change _ = (_ + (0:ℝ)) - (_ + (0:ℝ)) <;> rw [add_zero,add_zero] <;> rfl
  intro t ht
  refine ⟨q i + (t-y 0),?_,by simpa only [add_sub_cancel] using splice_shift eq (t-y 0)⟩
  have le := h.straight.1
  rw [mem_uIcc] at ht
  cases rev <;> simp only [i,j,Bool.false_eq_true,↓reduceIte] at gap ⊢ <;>
    rcases ht with h|h <;> constructor <;> linarith only [le,gap,h]

end
end Tame.Ray.Box.Common
