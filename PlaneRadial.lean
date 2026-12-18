module

public import CylinderCoordinates

@[expose] public section

/-! The distance to the image of one point on a flat plane is a proper
height function on the plane, for any ambient homeomorphism. -/
namespace Tame
open Set Topology Function
noncomputable section

def planePoint (x : ℝ × ℝ) : Space := Cylinder.coord.symm (x,0)

theorem planePoint_zero : planePoint 0 = 0 := by
  exact map_zero Cylinder.coord.symm

theorem planePoint_closed : IsClosedEmbedding planePoint := by
  have left : LeftInverse (fun y : Space => (Cylinder.coord y).1) planePoint :=
    fun x => congrArg Prod.fst (Cylinder.coord.apply_symm_apply (x,0))
  exact left.isClosedEmbedding Cylinder.coord.continuous.fst
    (Cylinder.coord.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem plane_image_compact_level (H : Space ≃ₜ Space) (c : Space) (r : ℝ) :
    IsCompact {x : ℝ × ℝ | ‖H (planePoint x) - c‖ = r} := by
  have cp := (H.isClosedEmbedding.comp planePoint_closed).isCompact_preimage (isCompact_sphere c r)
  simpa only [preimage,Metric.sphere,comp_apply,dist_eq_norm,Set.mem_setOf_eq] using cp

end
end Tame
