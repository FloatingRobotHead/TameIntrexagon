module

public import SweepLiftFive
public import SweepThresholdLimit

@[expose] public section

/-! The second time may also be frozen at its limit. The rear band
provides lifts uniform in both of the moving endpoints. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {rev : Bool} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {C J : Set Space}

theorem limit_order (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (left : K.curve (u 0) ≠ K.curve (u 1)) (right : K.curve (u 0) ≠ K.curve (u 5))
    (band : RearBand K J u C) (ne : C.Nonempty) :
    ∀ᶠ a in 𝓝 (u 0), ∀ᶠ i in atTop, ∀ F ∈ C,
      ∃ f, K.curve f = F ∧ FiveOrder ![a,u 1,f,v i 4,v i 5] := by
  let w := fun i => Function.update (v i) (1:Fin 6) (u 1)
  have c (j) := tendsto_pi_nhds.mp cv j
  have cw : Tendsto w atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases e : j = 1
    · subst j
      simp only [w,Function.update_self]
      exact tendsto_const_nhds
    · simp only [w,Function.update_of_ne e]
      exact c j
  have lift : ∀ᶠ i in atTop, ∀ F ∈ C, ∃ f ∈ uIoo (u 1) (v i 4), K.curve f = F := by
    simpa only [w,Function.update_self,Function.update_of_ne (by decide : (4:Fin 6) ≠ 1)]
      using cw.eventually band.lift
  have sep : u 1 ≠ u 4 := by
    obtain ⟨F,hF⟩ := ne
    obtain ⟨_,hf,_⟩ := mem_of_mem_nhds band.lift F hF
    intro eq
    simp [eq] at hf
  cases rev
  · have l : u 1 < u 0 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 0) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e.symm))
    have r : u 0 < u 5+1 :=
      (le_of_tendsto_of_tendsto' (c 0) ((c 5).add_const 1) (fun i => (ord i).2.le)).lt_of_ne
        (fun e => right ((congrArg K.curve e).trans (K.periodic _)))
    have mid : u 4 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 4) (c 1) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 4 by decide)).le)).lt_of_ne sep.symm
    filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with a lo hi
    filter_upwards [lift,(c 4).eventually_lt_const mid,((c 5).add_const 1).eventually_const_lt hi]
      with i take il ir
    intro F hF
    obtain ⟨f,hf,eq⟩ := take F hF
    rw [uIoo_of_gt il] at hf
    refine ⟨f,eq,Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,ir⟩⟩
    intro j
    fin_cases j
    · exact lo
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
    have mid : u 1 < u 4 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 4) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 4 by decide)).le)).lt_of_ne sep
    have r' : u 5-1 < u 0 := by linarith only [r]
    filter_upwards [gt_mem_nhds l,lt_mem_nhds r'] with a lo hi
    have ah : u 5 < a+1 := by linarith only [hi]
    filter_upwards [lift,(c 4).eventually_const_lt mid,(c 5).eventually_lt_const ah]
      with i take il ir
    intro F hF
    obtain ⟨f,hf,eq⟩ := take F hF
    rw [uIoo_of_lt il] at hf
    refine ⟨f,eq,Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,ir⟩⟩
    intro j
    fin_cases j
    · exact lo
    · exact hf.1
    · exact hf.2
    · exact (ord i).1 (show (4 : Fin 6) < 5 by decide)

end
end Tame.Ray.Box.Mixed.Sweep
