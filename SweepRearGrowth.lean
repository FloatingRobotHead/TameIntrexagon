module

public import RowData

@[expose] public section

/-!
# Control of the line growth on the rear arc

The two rear clocks retain the original orientation inside the test.
Taking their minimum and maximum recovers that orientation after either
choice of traversal, including in the limit.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem rear_growth (z : (A.test m n k).S) :
    ∃ b : LineParam, increase K b (A.clock6 z 3) (A.clock6 z 4 - A.clock6 z 3) ∈
      Icc (rate A.H m / 2) (2 * rate A.H m) := by
  let D := A.test m n k
  let x := z.val.1
  let g := growth K D.hw D.hs x true
  let c := D.C true x
  have eq : g * c = rate A.H m :=
    (z.property.1 true).trans ((congrFun (A.control.levels _) true).trans
      (tripleLevels_second _ _ _ _))
  have cb : c ∈ Icc (3/4:ℝ) (5/4) := (A.control.marked _).bc true x
  have pos := rate_pos A.pos m
  have gp : 0 < g := pos_of_mul_pos_left (eq.trans_gt pos) (by linarith [cb.1])
  refine ⟨wz K D.hw D.hs x,?_⟩
  have hgap : A.clock6 z 4 - A.clock6 z 3 = gap D.w x true :=
    add_sub_cancel_left _ _
  rw [hgap]
  change g ∈ Icc (rate A.H m / 2) (2 * rate A.H m)
  constructor <;> nlinarith only [eq,gp,cb.1,cb.2]

theorem rear_growth_limit {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    (cv : Tendsto v atTop (𝓝 u))
    (good : ∀ n, ∃ b : LineParam, increase K b (min (v n 2) (v n 3))
      (max (v n 2) (v n 3) - min (v n 2) (v n 3)) ∈ Icc (rate A.H m / 2) (2 * rate A.H m)) :
    ∃ b : LineParam, increase K b (min (u 2) (u 3))
      (max (u 2) (u 3) - min (u 2) (u 3)) ∈ Icc (rate A.H m / 2) (2 * rate A.H m) := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose b hb using good
  obtain ⟨l,φ,mono,lim⟩ := CompactSpace.tendsto_subseq b
  let X := LineParam × (Fin 6 → ℝ)
  have t (i : Fin 6) : Continuous (fun q : X => q.2 i) := (continuous_apply i).comp continuous_snd
  have lo := (t 2).min (t 3)
  have hi := (t 2).max (t 3)
  have cont := increase_cont (K := K) (continuous_fst (X := LineParam)) lo (hi.sub lo)
  refine ⟨l,isClosed_Icc.mem_of_tendsto ((cont.tendsto (l,u)).comp
    (lim.prodMk_nhds (cv.comp mono.tendsto_atTop))) ?_⟩
  exact Eventually.of_forall fun j => hb (φ j)

theorem rear_growth_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ Icc (rate A.H m / 2) (2 * rate A.H m), |x| < ε := by
  have cv : Tendsto (fun m => 2 * rate A.H m) atTop (𝓝 0) := by
    simpa using (rate_tendsto A.H).const_mul 2
  filter_upwards [cv.eventually_lt_const he] with m small x hx
  rw [abs_of_nonneg ((half_pos (rate_pos A.pos m)).le.trans hx.1)]
  exact hx.2.trans_lt small

end
end Tame.Ray.Box.ScaleArray
