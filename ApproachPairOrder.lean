module

public import ApproachEarly
public import PairedExit

@[expose] public section

/-! Mixed pairs: the first two times come from a contact converging
from one side, while the fourth time may come from a different record.
The cyclic gap is strict because the first contact differs from P. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {rev : Bool} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

theorem approach_pair_order (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (left : K.curve (u 1) ≠ K.curve (u 2)) (right : K.curve (u 1) ≠ K.curve (u 5)) :
    ∀ᶠ i in atTop, (if rev then u 1 < v i 1 else v i 1 < u 1) →
      ∀ b : ℝ, (if rev then u 3 < b ∧ b < u 5 else u 5 < b ∧ b < u 3) →
      ∀ f ∈ uIcc (u 2) (u 3), FiveOrder ![u 1,v i 1,f,b,u 5] := by
  have c (j) := tendsto_pi_nhds.mp cv j
  cases rev
  · have l : u 2 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 2) (c 1) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 2 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e.symm))
    have s : u 3 ≤ u 2 := le_of_tendsto_of_tendsto' (c 3) (c 2) (fun i =>
      ((ord i).1 (show (2:Fin 6) < 3 by decide)).le)
    have r : u 1 < u 5+1 :=
      (le_of_tendsto_of_tendsto' (c 1) ((c 5).add_const 1) (fun i =>
        (((ord i).1 (show (0:Fin 6) < 1 by decide)).trans (ord i).2).le)).lt_of_ne
        (fun e => right ((congrArg K.curve e).trans (K.periodic _)))
    filter_upwards [(c 1).eventually_const_lt l] with i hi past b hb f hf
    rw [uIcc_of_ge s] at hf
    refine Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,r⟩
    intro k
    fin_cases k
    · exact past
    · exact hf.2.trans_lt hi
    · exact hb.2.trans_le hf.1
    · exact hb.1
  · have l : u 1 < u 2 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 2) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 2 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e))
    have s : u 2 ≤ u 3 := le_of_tendsto_of_tendsto' (c 2) (c 3) (fun i =>
      ((ord i).1 (show (2:Fin 6) < 3 by decide)).le)
    have r : u 5 < u 1+1 :=
      (le_of_tendsto_of_tendsto' (c 5) ((c 1).add_const 1) (fun i =>
        ((ord i).2.trans (add_lt_add_left ((ord i).1 (show (0:Fin 6) < 1 by decide)) 1)).le)).lt_of_ne
        (fun e => right ((K.periodic _).symm.trans (congrArg K.curve e.symm)))
    filter_upwards [(c 1).eventually_lt_const l] with i hi past b hb f hf
    rw [uIcc_of_le s] at hf
    refine Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,r⟩
    intro k
    fin_cases k
    · exact past
    · exact hi.trans_le hf.1
    · exact hf.2.trans_lt hb.1
    · exact hb.2

end
end Tame.Ray.Box.Mixed.Sweep
