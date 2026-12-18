module

public import PictureEquations

@[expose] public section

/-! The nearer contact in the limiting affine model is also the nearer
contact on the original rays along every sufficiently late record of
the chosen subsequence. The common raw station margin is retained. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ}

theorem factor_strictMono (A : ScaleArray K L) (t : Fin 6 → ℝ) : StrictMono (A.factor t) := by
  intro r s rs
  exact add_lt_add_right (div_lt_div_of_pos_right rs ((A.R 0).hc.trans_le (le_max_left _ _))) _

namespace Cluster
variable (c : A.Cluster m n E a other) {rev : Bool}

theorem station_order_iff : c.StationOrder rev ↔ c.r rev < c.r (!rev) := by
  cases rev <;> exact (A.factor_strictMono c.t).lt_iff_lt

theorem station_gap_late (ord : c.StationOrder rev) : ∀ᶠ k in atTop,
    A.mark (c.z (c.φ k)) rev + (A.R 0).σ ≤ A.mark (c.z (c.φ k)) (!rev) := by
  have near := c.station_order_iff.mp ord
  filter_upwards [(c.cr rev).eventually_lt (c.cr (!rev)) near] with k hk
  have sep : (A.R 0).σ ≤
      |A.mark (c.z (c.φ k)) false - A.mark (c.z (c.φ k)) true| :=
    (A.control.common (cell m n (c.φ k))).2.1.ge.trans (c.z (c.φ k)).property.2.2.1
  cases rev
  · change A.mark _ false < A.mark _ true at hk
    rw [abs_of_neg (sub_neg.mpr hk)] at sep
    simp only [Bool.not_false]
    linarith only [sep]
  · change A.mark _ true < A.mark _ false at hk
    rw [abs_of_pos (sub_pos.mpr hk)] at sep
    simp only [Bool.not_true]
    linarith only [sep]

theorem station_gap (ord : c.StationOrder rev) :
    c.r rev + (A.R 0).σ ≤ c.r (!rev) :=
  le_of_tendsto_of_tendsto ((c.cr rev).add_const _) (c.cr (!rev)) (c.station_gap_late ord)

end Cluster
end
end Tame.Ray.Box.ScaleArray
