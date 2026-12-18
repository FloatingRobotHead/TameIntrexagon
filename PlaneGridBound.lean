module

public import PlaneCell
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-! Only finitely many closed cells of a fixed positive mesh meet a compact set. -/
namespace Tame.PlaneHull
open Set Metric
local notation "P" => (ℝ × ℝ)

theorem grid_finite {r : ℝ} (p : 0 < r) {K : Set P} (cp : IsCompact K) :
    {i : ℤ × ℤ | (cell r i ∩ K).Nonempty}.Finite := by
  obtain ⟨B,sub⟩ := cp.isBounded.subset_closedBall 0
  let I := Icc ⌊(-B-r)/r⌋ ⌊B/r⌋
  have bound {x : ℝ} {i : ℤ} (hx : ‖x‖ ≤ B) (hi : x ∈ Icc (r*i) (r*i+r)) :
      i ∈ I := by
    rw [Real.norm_eq_abs,abs_le] at hx
    obtain ⟨lo,up⟩ := hi
    have a : (-B-r)/r ≤ (i : ℝ) := (div_le_iff₀ p).mpr (by linarith)
    have b : (i : ℝ) ≤ B/r := (le_div_iff₀ p).mpr (by linarith)
    exact ⟨by simpa using Int.floor_mono a,by simpa using Int.floor_mono b⟩
  have finite : I.Finite := finite_Icc _ _
  apply (finite.prod finite).subset
  rintro i ⟨x,hx,hk⟩
  have sm := sub hk
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at sm
  exact ⟨bound sm.1 hx.1,bound sm.2 hx.2⟩

end Tame.PlaneHull
