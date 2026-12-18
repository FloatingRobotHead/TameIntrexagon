module

public import TriangleFrame
public import TriangleWeights
public import ResolveCrossing

@[expose] public section

/-!
# A radial bound certifies a triangle crossing

The scalar weights are computed relative to A. The three linear forms
jointly separate vectors, so those weights give vector identities. Their
normalizations then recover the affine identities in the original space.
-/
namespace Tame.Directions
open Set

/-- After a strict piercing at the limit, a point of the original path
approaching W from the side of U resolves the crossing into a trefoil. -/
theorem triangle_pierce {A U V W Z D : Space} {S G H : Space →ₗ[ℝ] ℝ} {m n r : ℝ}
    (ind : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0)
    (gd : G (D-A)=0) (hd : H (D-A)=0) (hw : H (W-A)=0) (hz : H (Z-A)=0)
    (sw : 0 < S (W-A)) (wm : S (W-A) < m) (sz : 0 < S (Z-A)) (zm : S (Z-A) < m)
    (mu : m < S (U-A)) (un : S (U-A) < n) (mv : m < S (V-A)) (vn : S (V-A) < n)
    (nd : n < S (D-A)) (nw : G (W-A) < 0) (pz : 0 < G (Z-A))
    (opp : H (U-A)*H (V-A) < 0)
    (align : (G (U-A)-r)*H (V-A) = (G (V-A)-r)*H (U-A)) (hr : 0 < r)
    (small : r*S (D-A) < G (Z-A)*(S (D-A)-n))
    {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {q | q ∈ J ∧ 0 < H (U-A)*H (f q-A)}) :
    ∃ q ∈ J, TrefoilHexagon ![A,U,V,f q,Z,D] := by
  have sd := sw.trans (wm.trans (mu.trans (un.trans nd)))
  obtain ⟨span, separate⟩ :=
    triangle_frame ind sd gd hd sw sz nw pz hw hz (left_ne_zero_of_mul opp.ne)
  obtain ⟨a,z,w,C,t,l,p,ha,hz',hw',hC,ht,hl,hp,sumd,sumv,ds,dg,vs,vg,vh⟩ :=
    triangle_weights sw wm sz zm mu un mv vn nd nw pz opp align hr small
  have drel : D-A = z • (Z-A) + w • (W-A) := by
    apply separate
    · simpa only [map_add, map_smul, smul_eq_mul] using ds
    · simpa only [map_add, map_smul, smul_eq_mul, gd] using dg
    · simp only [map_add, map_smul, hd, hz, hw, smul_zero, add_zero]
  have vrel : V-A = (-C) • (U-A) + t • (D-A) + l • (Z-A) +
      p • ((z/(z+w)) • (Z-A) + (w/(z+w)) • (W-A)) := by
    apply separate
    · simpa only [map_add, map_smul, smul_eq_mul] using vs
    · simpa only [map_add, map_smul, smul_eq_mul, gd, mul_zero, add_zero] using vg
    · simpa only [map_add, map_smul, smul_eq_mul, hd, hz, hw, mul_zero, add_zero] using vh
  have mix : z/(z+w)+w/(z+w) = 1 := by rw [← add_div, div_self (add_pos hz' hw').ne']
  have dabs : D = z • Z + w • W - a • A := by
    calc
      D = (D-A) + (z+w-a) • A := by rw [sumd, one_smul, sub_add_cancel]
      _ = z • Z + w • W - a • A := by rw [drel]; module
  have vabs : V = (-C) • U + t • D + l • Z + p • ((z/(z+w)) • Z + (w/(z+w)) • W) := by
    calc
      V = (V-A) + (-C+t+l+p*(z/(z+w)+w/(z+w))) • A := by
        rw [mix, mul_one, sumv, one_smul, sub_add_cancel]
      _ = _ := by rw [vrel]; module
  exact resolve_crossing span ha hz' hw' hC ht hl hp sumd sumv dabs vabs H hd hw hz cf eq approach

end Tame.Directions
