module

public import SweepRearGrowth
public import SweepThresholdGap
public import SweepThresholdLimit
public import ArrayEnds

@[expose] public section

/-!
# Excluding segments on a rear arc of a diagonal limit

The multiplier bounds survive extraction and give strict growth at each
fixed outer index. The upper bound tends to zero with the outer index.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Mixed.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem rear_diagonal (A : ScaleArray K L) {p : ℝ} (off : K.curve p ∉ A.J) :
    ∀ᶠ m in atTop, ∀ (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto v atTop (𝓝 u) →
      (∀ n i, v n i ∈ Icc (0:ℝ) 2) →
      (∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ A.J) →
      (∀ n, ∃ b : LineParam, increase K b (min (v n 2) (v n 3))
        (max (v n 2) (v n 3)-min (v n 2) (v n 3)) ∈ Icc (rate A.H m / 2) (2*rate A.H m)) →
      u 2 ≠ u 3 ∧ ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
        ∀ F ∈ K.curve '' uIcc (u 2) (u 3), K.curve p ∉ segment ℝ Y F := by
  obtain ⟨ε,he,ok⟩ := rear_tolerance A.right_closed off
  filter_upwards [A.rear_growth_small he] with m small v u cv bound arc growth
  obtain ⟨b,hb⟩ := A.rear_growth_limit cv growth
  have ne : u 2 ≠ u 3 := by
    intro eq
    have pos := (half_pos (rate_pos A.pos m)).trans_le hb.1
    simp [eq,increase] at pos
  have mem (i : Fin 6) : u i ∈ Icc (0:ℝ) 2 :=
    isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp cv i) (Eventually.of_forall fun n => bound n i)
  have hw : min (u 2) (u 3) ∈ Icc (0:ℝ) 2 :=
    ⟨le_min (mem 2).1 (mem 3).1,(min_le_left _ _).trans (mem 2).2⟩
  have sub : K.curve '' uIcc (u 2) (u 3) ⊆ A.J := by
    rintro _ ⟨f,hf,rfl⟩
    exact rear_limit cv A.right_closed arc _ hf
  have out := ok _ _ b hw min_le_max sub (small _ hb)
  refine ⟨ne,?_⟩
  rcases ne.lt_or_gt with lt|lt
  · rw [min_eq_left lt.le,max_eq_right lt.le] at out
    rwa [uIcc_of_le lt.le]
  rw [min_eq_right lt.le,max_eq_left lt.le] at out
  rwa [uIcc_of_ge lt.le,segment_symm]

end
end Tame.Ray.Box.ScaleArray
