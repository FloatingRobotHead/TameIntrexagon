module

public import SweepFlatAll

@[expose] public section

/-! A fixed earlier middle vertex can replace the first vertex of a
later record. The old first vertex controls the cyclic wrap. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {rev : Bool} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

theorem eventually_precedes (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (left : K.curve (u 0) ≠ K.curve (u 1)) :
    ∀ᶠ j in atTop, (if rev then v j 1 < u 1 else u 1 < v j 1) →
      ∀ᶠ i in atTop, ∀ f ∈ uIoo (v i 1) (v i 4), FiveOrder ![v j 1,v i 1,f,v i 4,v i 5] := by
  have c (j) := tendsto_pi_nhds.mp cv j
  cases rev
  · have l : u 1 < u 0 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 0) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e.symm))
    filter_upwards [(c 1).eventually_lt_const l] with j hj early
    change u 1 < v j 1 at early
    filter_upwards [(c 0).eventually_const_lt hj,(c 1).eventually_lt_const early] with i ha hb f hf
    rw [uIoo_of_gt ((ord i).1 (by decide : (1:Fin 6) < 4))] at hf
    refine Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,ha.trans (ord i).2⟩
    intro k
    fin_cases k
    · exact hb
    · exact hf.2
    · exact hf.1
    · exact (ord i).1 (show (4 : Fin 6) < 5 by decide)
  · have l : u 0 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 0) (c 1) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e))
    filter_upwards [(c 1).eventually_const_lt l] with j hj early
    change v j 1 < u 1 at early
    filter_upwards [(c 0).eventually_lt_const hj,(c 1).eventually_const_lt early] with i ha hb f hf
    rw [uIoo_of_lt ((ord i).1 (by decide : (1:Fin 6) < 4))] at hf
    refine Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,(ord i).2.trans (add_lt_add_left ha 1)⟩
    intro k
    fin_cases k
    · exact hb
    · exact hf.1
    · exact hf.2
    · exact (ord i).1 (show (4 : Fin 6) < 5 by decide)

end
end Tame.Ray.Box.Mixed.Sweep
