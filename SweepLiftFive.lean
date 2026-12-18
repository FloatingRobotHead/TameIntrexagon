module

public import MarkerNeighborhood

@[expose] public section

/-! Hold the first time fixed near the limiting anchor and insert a
point of the rear arc between the two moving contacts. Only the two
gaps incident to the fixed time need to persist in the limit. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {rev : Bool} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

theorem fixed_order (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (left : K.curve (u 0) ≠ K.curve (u 1)) (right : K.curve (u 0) ≠ K.curve (u 5)) :
    ∀ᶠ a in 𝓝 (u 0), ∀ᶠ i in atTop, ∀ f ∈ uIoo (v i 1) (v i 4),
      FiveOrder ![a,v i 1,f,v i 4,v i 5] := by
  have c (j) := tendsto_pi_nhds.mp cv j
  cases rev
  · have l : u 1 < u 0 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 0) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e.symm))
    have r : u 0 < u 5+1 :=
      (le_of_tendsto_of_tendsto' (c 0) ((c 5).add_const 1) (fun i => (ord i).2.le)).lt_of_ne
        (fun e => right ((congrArg K.curve e).trans (K.periodic _)))
    filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with a lo hi
    filter_upwards [(c 1).eventually_lt_const lo,((c 5).add_const 1).eventually_const_lt hi]
      with i il ir
    intro f hf
    rw [uIoo_of_gt ((ord i).1 (by decide : (1:Fin 6) < 4))] at hf
    refine Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,ir⟩
    intro j
    fin_cases j
    · exact il
    · exact hf.2
    · exact hf.1
    · exact (ord i).1 (show (4 : Fin 6) < 5 by decide)
  · have l : u 0 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 0) (c 1) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e))
    have r : u 5 < u 0+1 :=
      (le_of_tendsto_of_tendsto' (c 5) ((c 0).add_const 1) (fun i => (ord i).2.le)).lt_of_ne
        (fun e => right ((K.periodic _).symm.trans (congrArg K.curve e.symm)))
    have r' : u 5-1 < u 0 := by linarith only [r]
    filter_upwards [gt_mem_nhds l,lt_mem_nhds r'] with a lo hi
    have ah : u 5 < a+1 := by linarith only [hi]
    filter_upwards [(c 1).eventually_const_lt lo,(c 5).eventually_lt_const ah] with i il ir
    intro f hf
    rw [uIoo_of_lt ((ord i).1 (by decide : (1:Fin 6) < 4))] at hf
    refine Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,ir⟩
    intro j
    fin_cases j
    · exact il
    · exact hf.1
    · exact hf.2
    · exact (ord i).1 (show (4 : Fin 6) < 5 by decide)

end
end Tame.Ray.Box.Mixed.Sweep
