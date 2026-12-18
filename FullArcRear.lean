module

public import FullArcRay
public import SweepRearGrowth

@[expose] public section

/-!
# Straightness of the limiting rear interval

The limiting growth vanishes even when the rear clocks stay apart.
For a collapsed interval the single point itself supplies a line base.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem rear_line {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {z : ∀ i, (A.test (m i) 0 (k i)).S} {q : Fin 6 → ℝ}
    (cv : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)) :
    q 3 ≤ q 4 ∧ ∃ l : LineParam, increase K l (q 3) (q 4 - q 3) = 0 ∧
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l := by
  have le : q 3 ≤ q 4 := by
    apply le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp cv 3) (tendsto_pi_nhds.mp cv 4)
    intro i
    have ord : StrictMono (A.clock6 (z i)) :=
      ((A.control.marked _).reg.real (z i).val (z i).property).fit.order
    exact (ord (by decide : (3:Fin 6) < 4)).le
  refine ⟨le,?_⟩
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose b hb using fun i => A.rear_growth (z i)
  obtain ⟨l,φ,mono,lim⟩ := CompactSpace.tendsto_subseq b
  rcases le.eq_or_lt with eq|lt
  · let a : Time := ⟨Int.fract (q 3),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    rw [← eq]
    refine ⟨(a,l.2),by simp [increase],?_⟩
    intro s hs
    have e : s = q 3 := le_antisymm hs.2 hs.1
    change K.curve s - K.curve (Int.fract (q 3)) ∈ Submodule.span ℝ {l.2.val}
    rw [e,knot_fract,sub_self]
    exact Submodule.zero_mem _
  let X := LineParam × (Fin 6 → ℝ)
  have t (i : Fin 6) : Continuous (fun y : X => y.2 i) := (continuous_apply i).comp continuous_snd
  have cont := increase_cont (K := K) (continuous_fst (X := LineParam)) (t 3) ((t 4).sub (t 3))
  let g (i : ℕ) := increase K (b i) (A.clock6 (z i) 3) (A.clock6 (z i) 4 - A.clock6 (z i) 3)
  have cg : Tendsto g atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hm.eventually (A.rear_growth_small he)] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi _ (hb i)
  have zero : increase K l (q 3) (q 4 - q 3) = 0 :=
    tendsto_nhds_unique ((cont.tendsto (l,q)).comp (lim.prodMk_nhds (cv.comp mono.tendsto_atTop)))
      (cg.comp mono.tendsto_atTop)
  refine ⟨l,zero,?_⟩
  simpa only [add_sub_cancel] using arc_of_zero (sub_pos.mpr lt) zero

end
end Tame.Ray.Box.Common
