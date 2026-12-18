module

public import PairTail

@[expose] public section

/-! Uniform distance from the last rear endpoint to the following hit.
This uniformity must be proved on the original scales, before choosing
the dyadic pairs. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {p : ℝ} {μ : ℕ → ℝ} {r : Limit p rev μ z} {ψ : ℕ → ℕ}

theorem Coherent.gap34 (c : Coherent A E rev P r ψ v u) : u 3 ≠ u 4 := by
  have ct (i : Fin 6) := tendsto_pi_nhds.mp c.cv i
  have lift : ∀ F ∈ K.curve '' uIcc (u 2) (u 3), ∃ f ∈ uIoo (u 1) (u 4), K.curve f = F :=
    mem_of_mem_nhds c.rear.band.lift
  obtain ⟨f,hf,eq⟩ := lift _ (mem_image_of_mem _ right_mem_uIcc)
  intro bad
  rw [bad] at eq
  cases rev
  · have span : u 1 ≤ u 4 + 1 := by
      apply le_of_tendsto_of_tendsto (ct 1) ((ct 4).add_const 1)
      refine Eventually.of_forall (fun i => ?_)
      have o : StrictAnti (v i) ∧ v i 0 < v i 5 + 1 := c.ord i
      exact (o.1 (show (0 : Fin 6) < 1 by decide)).le.trans
        (o.2.le.trans (add_le_add_left (o.1 (show (4 : Fin 6) < 5 by decide)).le _))
    have lo := le_of_tendsto_of_tendsto (ct 4) (ct 1) (Eventually.of_forall fun i =>
      ((c.ord i).1 (show (1:Fin 6) < 4 by decide)).le)
    rw [uIoo_of_ge lo] at hf
    exact knot_distinct K hf.1 (hf.2.trans_le span) eq.symm
  have span : u 4 ≤ u 1 + 1 := by
    apply le_of_tendsto_of_tendsto (ct 4) ((ct 1).add_const 1)
    refine Eventually.of_forall (fun i => ?_)
    have o : StrictMono (v i) ∧ v i 5 < v i 0 + 1 := c.ord i
    exact (o.1 (show (4 : Fin 6) < 5 by decide)).le.trans
      (o.2.le.trans (add_le_add_left (o.1 (show (0 : Fin 6) < 1 by decide)).le _))
  have lo := le_of_tendsto_of_tendsto (ct 1) (ct 4) (Eventually.of_forall fun i =>
    ((c.ord i).1 (show (1:Fin 6) < 4 by decide)).le)
  rw [uIoo_of_le lo] at hf
  exact knot_distinct K hf.2 (span.trans_lt (add_lt_add_left hf.1 _)) eq

theorem RowLifts.uniform_gap (h : RowLifts A E m rev z P v)
    (straight : ScaleArray.Sweep.Straight (A.p m) rev (A.μ m) z P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ < dist (v n 3) (v n 4) := by
  by_contra bad
  have fail (j : ℕ) : ∃ᶠ n in atTop, ¬ 1 / ((j:ℝ)+1) < dist (v n 3) (v n 4) := by
    intro nh
    exact bad ⟨_,by positivity,nh.mono fun _ ok => not_not.mp ok⟩
  obtain ⟨k,mono,small⟩ := extraction_forall_of_frequently fail
  obtain ⟨r,_,_⟩ := straight k mono
  obtain ⟨ψ,u,c⟩ := h.coherent r
  have cv := (tendsto_pi_nhds.mp c.cv 3).dist (tendsto_pi_nhds.mp c.cv 4)
  have pos := dist_pos.mpr c.gap34
  have tiny := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (half_pos pos)
  obtain ⟨j,lo,hi⟩ := ((cv.eventually_const_lt (half_lt_self pos)).and
    ((r.mono.comp c.mono).tendsto_atTop.eventually tiny)).exists
  exact small (r.φ (ψ j)) (hi.trans lo)

end
end Tame.Ray.Box.Mixed.Sweep
