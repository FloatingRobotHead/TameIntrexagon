module

public import Tame.TriangleTest

@[expose] public section

/-!
# Resolving a crossing along the projected arc

Only the vertex W moves. If it approaches from the side of U, the
coefficient of U with the triangle test's sign convention is positive.
The argument only needs closure, even for infinitely many contacts.
-/
namespace Tame.Directions
open Set Filter Topology Triangle

theorem resolve_crossing {A U V W Z D : Space} {a z w C t l m : ℝ}
    (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 < t) (hl : 0 < l) (hm : 0 < m)
    (sumd : z+w-a = 1) (sumv : -C+t+l+m = 1)
    (hd : D = z • Z + w • W - a • A)
    (hv : V = (-C) • U + t • D + l • Z + m • ((z/(z+w)) • Z + (w/(z+w)) • W))
    (H : Space →ₗ[ℝ] ℝ) (hd0 : H (D-A) = 0) (hw0 : H (W-A) = 0)
    (hz0 : H (Z-A) = 0) {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {r | r ∈ J ∧ 0 < H (U-A) * H (f r-A)}) :
    ∃ r ∈ J, TrefoilHexagon ![A,U,V,f r,Z,D] := by
  have cw : Tendsto f (𝓝 s) (𝓝 W) := eq ▸ cf.tendsto s
  have test := triangle_resolution span ha hz hw hC ht hl hm sumd sumv hd hv
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds cw
    tendsto_const_nhds tendsto_const_nhds
  have frame : Tendsto (fun r => (A,U,f r,Z)) (𝓝 s) (𝓝 (A,U,W,Z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (cw.prodMk_nhds tendsto_const_nhds))
  obtain ⟨r, ⟨jr, side⟩, sp, pos, resolve⟩ := ((mem_closure_iff_frequently.mp approach).and_eventually
    ((frame.eventually (eventually_span span)).and test)).exists
  refine ⟨r, jr, resolve ?_⟩
  have wa : H W = H A := sub_eq_zero.mp (by rwa [← map_sub])
  change Submodule.span ℝ {U-A, f r-A, Z-A} = ⊤ at sp
  have val := value_of_point (A := A) (U := U) (W := f r) (Z := Z)
    H (H W) (coeff_normal A U (f r) Z D)
  simp only [point_coeff sp, wa, ← map_sub, hd0, hz0, sub_self,
    mul_zero, add_zero, sub_zero] at val
  apply pos_of_mul_pos_left _ (sq_nonneg (H (U-A)))
  calc
    0 < (coeff A U (f r) Z D).2.2.1 * (H (U-A) * H (f r-A)) := mul_pos pos side
    _ = (coeff A U (f r) Z D).1 * H (U-A)^2 := by linear_combination -H (U-A) * val

end Tame.Directions
