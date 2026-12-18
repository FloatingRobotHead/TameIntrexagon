module

public import SliceMarker
public import SliceCoordinates
public import SweepTripleSlopes
public import Tame.TriangleTest

@[expose] public section

/-!
# A strict pentagon from a transverse slice

Normalize the two coefficients of the crossing on FG to obtain the
weights of the five-point marker. The same crossing supplies the frame
for every off-plane point M.
-/

namespace Tame.Triangle

theorem SliceGeometry.marker_span {E Q F G P M : Space} (g : SliceGeometry E Q F G P M) :
    Nonempty (Marker E Q F G P) ∧ Submodule.span ℝ {M-E,F-E,G-E} = ⊤ :=
  ⟨g.marker,g.1⟩

end Tame.Triangle

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Triangle
noncomputable section

/-- The slice inequality in the coordinates based at `P`. The determinant
condition says that `F` lies on the line through `Y` and `G`. -/
theorem sweep_cross {E Q F G P M Y : Space} {H l x : Space →ₗ[ℝ] ℝ} {d c : ℝ}
    (off : H M ≠ d) (he : H E = d) (hq : H Q = d) (hf : H F = d)
    (hg : H G = d) (hp : H P = d)
    (hc : c ∈ Ioo (0:ℝ) 1) (edge : Y = c • E + (1-c) • P)
    (line : x (F-Y) * l (G-Y) = l (F-Y) * x (G-Y))
    (lf : l (F-P) < l (Y-P)) (hy : l (Y-P) < l (Q-P))
    (hv : 0 < l (Q-P)) (ht : l (Q-P) < l (G-P))
    (slice : (slope l x P Q - slope l x P G) * l (Q-P) ∈
      uIoo 0 ((x (Y-P) - slope l x P G * l (Y-P)) *
        (l (G-P)-l (Q-P))/(l (G-P)-l (Y-P)))) :
    Nonempty (Marker E Q F G P) ∧ Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  have xv : x (Q-P) = slope l x P Q * l (Q-P) := (div_mul_cancel₀ _ hv.ne').symm
  have xg : x (G-P) = slope l x P G * l (G-P) :=
    (div_mul_cancel₀ _ (hv.trans ht).ne').symm
  refine (slice_geometry off he hq hf hg hp hc edge rfl rfl rfl xv rfl xg
    ?_ lf hy hv ht slice).marker_span
  rw [cutForm_apply,cutForm_apply,← xg]
  simp only [map_sub] at line ⊢
  linear_combination line

end
end Tame.Ray.Box.ScaleArray.Sweep
