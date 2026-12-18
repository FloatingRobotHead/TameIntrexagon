module

public import PentagonLimit
public import MarkerNeighborhood

@[expose] public section

/-!
# From the collapsed six times to an ordered five-tuple

Read the nearer hit first. When that hit is the blue one, the order of
traversal is reversed. Add one period to E to keep all lifted times in
a single turn and the other four vertices at their recorded times.
-/
namespace Tame.Ray.Box
noncomputable section

def fiveIdx (rev : Bool) : Fin 5 → Fin 6 :=
  if rev then ![0,5,4,3,2] else ![0,2,3,4,5]

def fiveTimes (t : Fin 6 → ℝ) (rev : Bool) : Fin 5 → ℝ :=
  fun j => t (fiveIdx rev j) + if rev ∧ j = 0 then 1 else 0

theorem curve_fiveTimes (K : Knot) (t : Fin 6 → ℝ) (rev : Bool) (j : Fin 5) :
    K.curve (fiveTimes t rev j) = K.curve (t (fiveIdx rev j)) := by
  unfold fiveTimes
  split
  · exact K.periodic _
  · rw [add_zero]

theorem fiveTimes_continuous (rev : Bool) : Continuous (fun t => fiveTimes t rev) :=
  continuous_pi fun j => (continuous_apply (fiveIdx rev j)).add continuous_const

theorem fiveOrder {t : Fin 6 → ℝ}
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) (rev : Bool) :
    Triangle.FiveOrder (fiveTimes t rev) := by
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := ord
  cases rev
  · refine Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₀,h₂,h₃,h₄]
    · simpa [fiveTimes,fiveIdx] using h₅
  · refine Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₅,h₄,h₃,h₂]
    · simpa [fiveTimes,fiveIdx] using h₀

end
end Tame.Ray.Box
