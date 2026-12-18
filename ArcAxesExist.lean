module

public import ArcMoving
public import SweepTripleCoordinates

@[expose] public section

/-! A nonzero secant in the plane extends to two planar directions.
Dual coordinates normalize the secant and the transverse direction. -/
namespace Tame.Arc

theorem normal_axes {H : Space →ₗ[ℝ] ℝ} {D : Space} (hn : H ≠ 0) (hd : D ≠ 0)
    (hz : H D = 0) :
    ∃ F X : Space →L[ℝ] ℝ, F D = 1 ∧ X D = 0 ∧
      ∃ Y : Space, H Y = 0 ∧ F Y = 0 ∧ X Y = 1 := by
  have plane : Module.finrank ℝ H.ker = 2 := by
    have proper : H.ker ≠ ⊤ := fun e => hn (LinearMap.ker_eq_top.mp e)
    have small := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,finrank_euclideanSpace_fin] at small
    have rank := H.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at rank
    have bound := H.range.finrank_le
    rw [Module.finrank_self] at bound
    omega
  have lt : Submodule.span ℝ {D} < H.ker := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_
    intro e
    rw [← e,finrank_span_singleton hd] at plane
    contradiction
  obtain ⟨Y,hy,off⟩ := Set.not_subset.mp (show ¬ (H.ker : Set Space) ⊆
    (Submodule.span ℝ {D} : Set Space) from lt.not_ge)
  obtain ⟨F,X,fd,fy,xd,xy,_⟩ := Ray.Box.ScaleArray.Sweep.coordinates hd off
  exact ⟨⟨F,F.continuous_of_finiteDimensional⟩,⟨X,X.continuous_of_finiteDimensional⟩,
    fd,xd,Y,hy,fy,xy⟩

theorem axes_sep {H : Space →ₗ[ℝ] ℝ} {F X : Space →L[ℝ] ℝ} {D Y : Space}
    (hn : H ≠ 0) (hz : H D = 0) (fv : F D = 1) (xv : X D = 0)
    (hy : H Y = 0) (fy : F Y = 0) (xy : X Y = 1)
    {R S : Space} (hr : H R = H S) (fr : F R = F S) (xr : X R = X S) : R = S := by
  have _ := fy
  obtain ⟨_,_,_,_,sep⟩ := axes (F := F.toLinearMap) (X := X.toLinearMap) hn hz hy xv
    (show 0 < X Y by rw [xy]; exact zero_lt_one) fv
  exact sep R S fr xr hr

end Tame.Arc
