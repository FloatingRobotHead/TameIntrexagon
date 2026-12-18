module

public import PlaneRadial
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# A pole outside the image of a plane

Follow the image of a line through the origin perpendicular to the
source plane. The preimage of a closed ball is compact, so this line
meets every positive level of the distance from the image of the origin.
-/
namespace Tame
open Set Function
noncomputable section
namespace Stereo

def north : Space := !₂[(0:ℝ),0,1]

theorem norm_sq (x : Space) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]

theorem north_norm : ‖north‖ = 1 := by
  have h := norm_sq north
  change _ = (0:ℝ)^2 + 0^2 + 1^2 at h
  nlinarith [norm_nonneg north]

theorem plane_pole (H : Space ≃ₜ Space) {r : ℝ} (hr : 0 < r) :
    ∃ p : Space, ‖p - H 0‖ = r ∧ ∀ x, H (planePoint x) ≠ p := by
  let l (t : ℝ) := H (t • north)
  have cl : Continuous l := H.continuous.comp (continuous_id.smul continuous_const)
  have back := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp H.symm.continuous
  have left : LeftInverse (fun y => H.symm y 2) l := by
    intro t
    change H.symm (H (t • north)) 2 = t
    rw [H.symm_apply_apply]
    exact mul_one t
  have cp := (left.isClosedEmbedding back cl).isCompact_preimage
    (isCompact_closedBall (H 0) r)
  obtain ⟨t,ht⟩ := (ne_univ_iff_exists_notMem _).mp cp.ne_univ
  simp only [mem_preimage,Metric.mem_closedBall,dist_eq_norm,not_le] at ht
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 t (cl.sub continuous_const).norm
    (show r ∈ Icc ‖l 0 - H 0‖ ‖l t - H 0‖ from
      ⟨by simpa [l] using hr.le,ht.le⟩)
  refine ⟨l u,hu,fun x e => ?_⟩
  have eq : planePoint x = u • north := H.injective e
  have vz := congrArg (fun z : Space => z 2) eq
  change 0 = u * 1 at vz
  rw [mul_one] at vz
  change ‖l u - H 0‖ = r at hu
  simp [l,← vz] at hu
  exact hr.ne hu

theorem frame {p c : Space} {r : ℝ} (hr : 0 < r) (hp : ‖p-c‖ = r) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, R (p-c) = r • north := by
  have e : ‖p-c‖ = ‖r • north‖ := by
    rw [hp,norm_smul,north_norm,mul_one,Real.norm_of_nonneg hr.le]
  exact ⟨(Submodule.span ℝ {p-c - r • north}).orthogonal.reflection,
    Submodule.reflection_sub e⟩

theorem below {x : Space} {r : ℝ} (hr : 0 < r) (hx : ‖x‖ = r)
    (away : x ≠ r • north) : x 2 < r := by
  have eq := norm_sq x
  rw [hx] at eq
  by_contra! ge
  have le : r^2 ≤ x 2 ^ 2 := by nlinarith
  have a : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
  have b : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
  have d : x 2 = r := by rw [a,b] at eq; nlinarith
  apply away
  ext i
  fin_cases i
  · exact a.trans (mul_zero r).symm
  · exact b.trans (mul_zero r).symm
  exact d.trans (mul_one r).symm

end Stereo
end
end Tame
