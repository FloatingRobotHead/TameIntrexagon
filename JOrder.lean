module

public import SweepFlatAll
public import ArmEndInside
public import ArcLate
public import MixedMarker

@[expose] public section

/-! Keep the ordering and the rear section while the second contact
moves between its limit and its actual parameter. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle
variable {K : Knot} {rev : Bool} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {C J S : Set Space}

theorem shrinking_order (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1)
    (left : K.curve (u 0) ≠ K.curve (u 1))
    (band : RearBand K J u C) (ne : C.Nonempty)
    (sj : SectionInterval K S J) (hp : IsClosed S)
    (lim : K.curve (u 1) ∈ J) (out : ∀ i, K.curve (v i 0) ∉ J) :
    ∀ᶠ i in atTop, K.curve (v i 1) ∈ J →
      ∀ q ∈ uIcc (u 1) (v i 1), K.curve q ∈ J ∧
        ∀ F ∈ C, ∃ f, K.curve f = F ∧ FiveOrder ![v i 0,q,f,v i 4,v i 5] := by
  have c (j) := tendsto_pi_nhds.mp cv j
  have lifts : ∀ᶠ i in atTop, ∀ q ∈ uIcc (u 1) (v i 1),
      ∀ F ∈ C, ∃ f ∈ uIoo q (v i 4), K.curve f = F := by
    refine Arc.eventually_on_uIcc tendsto_const_nhds (c 1) ?_
    intro q hq
    rw [uIcc_self,mem_singleton_iff] at hq
    subst q
    let w := fun z : ℕ × ℝ => Function.update (v z.1) (1:Fin 6) z.2
    have cw : Tendsto w (atTop ×ˢ 𝓝 (u 1)) (𝓝 u) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      by_cases e : j = 1
      · subst j
        simp only [w,Function.update_self]
        exact tendsto_snd
      simp only [w,Function.update_of_ne e]
      exact (c j).comp tendsto_fst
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
    have mid : u 4 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 4) (c 1) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 4 by decide)).le)).lt_of_ne sep.symm
    filter_upwards [lifts,(c 0).eventually_const_lt l,(c 4).eventually_lt_const mid]
      with i lift h0 h4 hi q hq
    have s01 := (ord i).1 (by decide : (0:Fin 6)<1)
    have s14 := (ord i).1 (by decide : (1:Fin 6)<4)
    have s45 := (ord i).1 (by decide : (4:Fin 6)<5)
    have gap := (ord i).2
    have cut : K.curve (v i 0-1) ∉ J := by rw [K.periodic.sub_eq]; exact out i
    refine ⟨sj.in_turn hp cut lim hi ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ q hq,?_⟩
    intro F hF
    obtain ⟨f,hf,eq⟩ := lift q hq F hF
    rw [mem_uIcc] at hq
    have qq : v i 4 < q ∧ q < v i 0 := by rcases hq with h|h <;> constructor <;> linarith
    rw [uIoo_of_gt qq.1] at hf
    refine ⟨f,eq,Or.inr ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,gap⟩⟩
    intro j
    fin_cases j
    · exact qq.2
    · exact hf.2
    · exact hf.1
    · exact s45
  · have l : u 0 < u 1 :=
      (le_of_tendsto_of_tendsto' (c 0) (c 1) (fun i =>
        ((ord i).1 (show (0:Fin 6) < 1 by decide)).le)).lt_of_ne
        (fun e => left (congrArg K.curve e))
    have mid : u 1 < u 4 :=
      (le_of_tendsto_of_tendsto' (c 1) (c 4) (fun i =>
        ((ord i).1 (show (1:Fin 6) < 4 by decide)).le)).lt_of_ne sep
    filter_upwards [lifts,(c 0).eventually_lt_const l,(c 4).eventually_const_lt mid]
      with i lift h0 h4 hi q hq
    have s01 := (ord i).1 (by decide : (0:Fin 6)<1)
    have s14 := (ord i).1 (by decide : (1:Fin 6)<4)
    have s45 := (ord i).1 (by decide : (4:Fin 6)<5)
    have gap := (ord i).2
    refine ⟨sj.in_turn hp (out i) lim hi ⟨h0,by linarith⟩ ⟨s01,by linarith⟩ q hq,?_⟩
    intro F hF
    obtain ⟨f,hf,eq⟩ := lift q hq F hF
    rw [mem_uIcc] at hq
    have qq : v i 0 < q ∧ q < v i 4 := by rcases hq with h|h <;> constructor <;> linarith
    rw [uIoo_of_lt qq.2] at hf
    refine ⟨f,eq,Or.inl ⟨Fin.strictMono_iff_lt_succ.mpr ?_,gap⟩⟩
    intro j
    fin_cases j
    · exact qq.1
    · exact hf.1
    · exact hf.2
    · exact s45

end Tame.Ray.Box.Mixed.Sweep
