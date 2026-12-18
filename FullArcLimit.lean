module

public import FullArcSequence
public import FullArcRear
public import CommonFarArc

@[expose] public section

/-!
# Relative positions at the outer limit

In the fixed lift, the marked hit V stays outside the section even at the
limit. The other hit T lies strictly between the fixed endpoint U and V
on their line. One of the two rear points is strictly between U and T.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 4 → ℝ} {q : Fin 6 → ℝ} {y : Fin 4 → ℝ}

structure Track (A : ScaleArray K L) (E : PlaneEquation A.P) (a b : ℝ) (rev : Bool)
    (m k : ℕ → ℕ) (z : ∀ i, (A.test (m i) 0 (k i)).S)
    (x : ℕ → Fin 4 → ℝ) (q : Fin 6 → ℝ) (y : Fin 4 → ℝ) : Prop where
  mono : StrictMono m
  stage : ∀ i, Stage A E a b rev (z i) (x i)
  clock : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)
  lifts : Tendsto x atTop (𝓝 y)
  blue : q 4 < q 5

theorem Track.ratio (h : Track A E a b rev m k z x q y) :
    Tendsto (fun i => A.μ (m i) 0 / A.p (m i)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (A.p_zero.comp h.mono.tendsto_atTop)
  · intro i
    exact div_nonneg (A.sizes (m i) 0).2.2.1.le (A.sizes (m i) 0).1.le
  intro i
  exact (div_le_iff₀ (A.sizes (m i) 0).1).mpr (by
    simpa only [Function.comp_apply,sq] using (A.sizes (m i) 0).2.2.2.2.2.2)

theorem Track.straight (h : Track A E a b rev m k z x q y) :
    q 3 ≤ q 4 ∧ ∃ l : LineParam, increase K l (q 3) (q 4-q 3) = 0 ∧
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l :=
  rear_line h.mono.tendsto_atTop h.clock

theorem Track.fixed_arc (h : Track A E a b rev m k z x q y) (same : A.I = A.J) (i : ℕ) :
    let p := projected A rev (z i)
    ∃ v, dist v p < A.p (m i) ∧ v 0 = p 0 ∧ v 4 = p 4 ∧
      ScaleArray.Cluster.Rebuilt (K := K) E (!rev) v ∧
      Triangle.Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound (m i) 0) ∧
      K.curve (v 3) ∉ K.activeImage A.P ∧ K.curve (v 4) ∉ A.I ∧
      ∀ u ∈ uIcc (v 0) (v 3), K.curve u ∈ A.I := by
  obtain ⟨v,d,e,f,r,_,w,safe,bd⟩ := (h.stage i).rebuilt
  refine ⟨v,d,e,f,r,bd,safe ?_,(h.stage i).far.1.recovered_arc same r.1.1 e f w⟩
  have hr := ((h.stage i).far.1.data same).2.1
  cases rev
  · change K.curve (A.clock6 (z i) 3 + 0) ∉ K.activeImage A.P
    rw [add_zero]; exact hr
  change K.curve (A.clock6 (z i) 4 + 0) ∉ K.activeImage A.P
  rw [add_zero]; exact hr

theorem Track.limits (h : Track A E a b rev m k z x q y)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) :
    let U := K.curve (finalTime rev a b)
    let W := K.curve (q 3)
    let T := K.curve (y 2)
    let V := K.curve (y 3)
    q 1 = q 0 ∧ U = K.curve (q 0) ∧ W ≠ U ∧
      K.curve (y (if rev then 1 else 0)) = W ∧
      Access K E (-1) V ∧ V ∉ A.I ∧
      ∃ d f : ℝ, 1 < d ∧ d < f ∧ T = U + d • (W-U) ∧ V = U + f • (W-U) := by
  intro U W T V
  have cq (j) := tendsto_pi_nhds.mp h.clock j
  have cv (j) : Tendsto (fun i => K.curve (A.clock6 (z i) j)) atTop (𝓝 (K.curve (q j))) :=
    (K.continuous.tendsto _).comp (cq j)
  have cx (j) : Tendsto (fun i => K.curve (x i j)) atTop (𝓝 (K.curve (y j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp h.lifts j)
  have gap : Tendsto (fun i => |A.clock6 (z i) 1 - A.clock6 (z i) 0|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun i => (h.stage i).gap.le)
      (A.p_zero.comp h.mono.tendsto_atTop)
  have collapsed : q 1 = q 0 :=
    sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((cq 1).sub (cq 0)).abs gap))
  have lift (i) := (h.stage i).lifts
  have front : U = K.curve (q 0) := by
    have eq : U = K.curve (q (if rev then 0 else 1)) :=
      tendsto_nhds_unique tendsto_const_nhds
        ((cv (if rev then 0 else 1)).congr fun i => by cases rev <;> exact (lift i).2.2.2.2.2.1.symm)
    cases rev <;> simpa [collapsed] using eq
  have rear : K.curve (y (if rev then 1 else 0)) = W := by
    apply tendsto_nhds_unique (cx _) ((cv 3).congr ?_)
    intro i
    cases rev
    · exact (lift i).2.2.1.symm
    exact (lift i).2.2.2.1.symm
  have t : T = hit K q (!rev) := by
    apply tendsto_nhds_unique (cx 2) ((cv (if !rev then 5 else 2)).congr ?_)
    intro i
    cases rev <;> exact (lift i).2.2.2.2.1.symm
  have v : V = hit K q rev :=
    tendsto_nhds_unique (cx 3) ((cv (if rev then 5 else 2)).congr fun i =>
      by cases rev <;> exact (lift i).2.2.2.2.2.2.symm)
  have neg : Access K E (-1) V := by
    apply (access_compact K E (-1)).isClosed.mem_of_tendsto (cx 3)
    exact Eventually.of_forall fun i => access_curve.mpr (by simpa using (lift i).1.negV)
  obtain ⟨d,f,hd,hf,ne,td,vf⟩ := ray_limits (z := z) h.mono.tendsto_atTop
    (fun i => (h.stage i).precise) (fun i => (h.stage i).far.2.1) h.clock
  refine ⟨collapsed,front,by rw [front]; exact ne,rear,neg,no_negative only neg,d,f,hd,hf,?_,?_⟩
  · rw [front,t,td]
  rw [front,v,vf]

end
end Tame.Ray.Box.Common
