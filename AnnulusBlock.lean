module

public import CylinderBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Thickening a planar annulus by a closed interval. -/
namespace Tame.Cylinder
open Set Topology Real
noncomputable section
local notation "P" => (ℝ × ℝ)

def ann (r : ℝ) : Set P := {x | exp (-r) ≤ ‖x‖ ∧ ‖x‖ ≤ exp r}
def thick (S : Set P) (r : ℝ) : Set Space := coord ⁻¹' (S ×ˢ Icc (-r) r)

theorem thick_open (S : Set P) (r : ℝ) :
    interior (thick S r) = coord ⁻¹' (interior S ×ˢ Ioo (-r) r) := by
  change interior (coord.toHomeomorph ⁻¹' (S ×ˢ Icc (-r) r)) =
    coord.toHomeomorph ⁻¹' (interior S ×ˢ Ioo (-r) r)
  rw [← Homeomorph.preimage_interior,interior_prod_eq,interior_Icc]

theorem thick_mono {S T : Set P} {r R : ℝ} (ne : T.Nonempty) (pos : 0 < r)
    (h : thick T r ⊆ interior (thick S R)) : T ⊆ interior S ∧ r < R := by
  rw [thick_open] at h
  have go (x : P) (hx : x ∈ T) : x ∈ interior S ∧ r ∈ Ioo (-R) R := by
    have e := @h (coord.symm (x,r))
    simpa only [thick,mem_preimage,coord.apply_symm_apply,mem_prod] using
      e (by simpa [thick] using And.intro hx (show r ∈ Icc (-r) r from ⟨by linarith,le_rfl⟩))
  obtain ⟨x,hx⟩ := ne
  exact ⟨fun y hy => (go y hy).1,(go x hx).2.2⟩

theorem plane_thick {C S : Set P} (h : C ⊆ interior S) {r : ℝ} (hr : 0 < r) :
    planePoint '' C ⊆ interior (thick S r) := by
  rw [thick_open]
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_preimage,planePoint,coord.apply_symm_apply]
  exact ⟨h hx,neg_lt_zero.mpr hr,hr⟩

theorem thick_small {C : Set P} (cp : IsCompact C) {U : Set Space} (op : IsOpen U)
    (sub : planePoint '' C ⊆ U) :
    ∃ V : Set P, IsOpen V ∧ C ⊆ V ∧ ∃ r : ℝ, 0 < r ∧ thick V r ⊆ U := by
  let W := coord.symm ⁻¹' U
  have sw : C ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    exact sub (mem_image_of_mem planePoint hx)
  obtain ⟨V,T,ov,ot,hv,ht,h⟩ := generalized_tube_lemma cp isCompact_singleton
    (op.preimage coord.symm.continuous) sw
  obtain ⟨r,hr,le⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ot.mem_nhds (ht (mem_singleton _)))
  refine ⟨V,ov,hv,r,hr,fun x hx => ?_⟩
  have e : coord x ∈ V ×ˢ T :=
    ⟨hx.1,le (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]; exact hx.2)⟩
  have k := h e
  rwa [mem_preimage,coord.symm_apply_apply] at k

end
end Tame.Cylinder
