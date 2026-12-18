module

public import SweepBehind

@[expose] public section

/-!
# The clearance of a fixed point from the entire rear section

Use the period-one lift that puts the fixed point immediately after
the rear arc. A single open interval disjoint from the preimage of
the closed section supplies both endpoint margins in every turn.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Topology Filter
noncomputable section
variable {K : Knot} {J : Set Space} {p : ℝ}

theorem rear_clearance (closed : IsClosed J) (off : K.curve p ∉ J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w z : ℝ, w ≤ z → K.curve '' Icc w z ⊆ J →
      ∃ v : ℝ, K.curve (w+v) = K.curve p ∧ z-w + δ ≤ v ∧ v+δ ≤ 1 := by
  have around := (closed.isOpen_compl.preimage K.continuous).mem_nhds (x := p) off
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp around
  refine ⟨δ,pos,?_⟩
  intro w z wz arc
  let j := ⌊p-w⌋
  let v := Int.fract (p-w)
  have add : w + v + (j:ℝ) = p := by
    rw [add_assoc,show v + (j:ℝ) = p-w from Int.fract_add_floor _,add_sub_cancel]
  have shift (x : ℝ) : K.curve (x + (j:ℝ)) = K.curve x := by
    simpa only [mul_one] using K.periodic.int_mul j x
  have eq : K.curve (w+v) = K.curve p := (shift _).symm.trans (congrArg K.curve add)
  have after : z < w + v := by
    by_contra! le
    apply off
    rw [← eq]
    exact arc (mem_image_of_mem _ ⟨le_add_of_nonneg_right (Int.fract_nonneg _),le⟩)
  have gap (x : ℝ) (hx : K.curve x ∈ J) : δ ≤ |x + (j:ℝ) - p| := by
    by_contra! close
    have mem : x + (j:ℝ) ∈ Metric.ball p δ := by rwa [Metric.mem_ball,Real.dist_eq]
    exact sub mem (by rwa [shift])
  have low := gap z (arc (mem_image_of_mem _ ⟨wz,le_rfl⟩))
  have high := gap (w+1) (by
    rw [K.periodic]
    exact arc (mem_image_of_mem _ ⟨le_rfl,wz⟩))
  rw [abs_of_nonpos (by linarith only [add,after] : z + (j:ℝ) - p ≤ 0)] at low
  have one : v < 1 := Int.fract_lt_one _
  rw [abs_of_nonneg (by linarith only [add,one] : 0 ≤ w+1 + (j:ℝ) - p)] at high
  exact ⟨v,eq,by linarith only [add,low],by linarith only [add,high]⟩

/-- The tolerance is chosen before the level, any endpoints on the
rear arc, the line parameter, and the convex weight on the chord. -/
theorem rear_tolerance (closed : IsClosed J) (off : K.curve p ∉ J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (w z : ℝ) (b : LineParam), w ∈ Icc (0:ℝ) 2 → w ≤ z →
      K.curve '' Icc w z ⊆ J → |increase K b w (z-w)| < ε →
      ∀ Y ∈ segment ℝ (K.curve w) (K.curve z),
      ∀ F ∈ K.curve '' Icc w z, K.curve p ∉ segment ℝ Y F := by
  obtain ⟨δ,pos,clear⟩ := rear_clearance closed off
  obtain ⟨ε,he,ok⟩ := ScaleArray.Sweep.rear_exclusion K pos
  refine ⟨ε,he,?_⟩
  intro w z b hw wz arc small
  obtain ⟨v,eq,low,high⟩ := clear w z wz arc
  have out := ok w (z-w) v b hw (sub_nonneg.mpr wz) low high small
  rwa [add_sub_cancel,eq] at out

end
end Tame.Ray.Box.Mixed.Sweep
