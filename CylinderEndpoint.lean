module

public import CylinderIsotopy
public import CylinderGerm
public import RoundTransferLattice
public import IntrexagonExact

@[expose] public section

/-! A local chart of a single bounded-height cylinder map suffices.
Only its restriction on a nonempty open set enters the proof. -/
namespace Tame.Cylinder
open Filter Topology Set
noncomputable section

def project (x : Space) : Base := cover (coord x)

theorem germ_preserves (H : Space ≃ₜ Space) (F : Base ≃ₜ Base) {B : ℝ}
    (hb : ∀ z, |(F z).2 - z.2| ≤ B) (p : Space)
    (hp : ∀ᶠ x in 𝓝 p, project (H x) = F (project x)) : PreservesRound H := by
  let h := coord.symm.toHomeomorph.trans (H.trans coord.toHomeomorph)
  have he (z : Total) : h z = coord (H (coord.symm z)) := rfl
  have eq : ∀ᶠ z in 𝓝 (coord p), cover (h z) = F (cover z) := by
    have c : Tendsto coord.symm (𝓝 (coord p)) (𝓝 p) := by
      simpa using coord.symm.continuous.tendsto (coord p)
    filter_upwards [c.eventually hp] with z hz
    simpa only [project,he,coord.apply_symm_apply] using hz
  obtain ⟨G,gl,ge⟩ := lift_germ F h (coord p) eq
  apply PreservesRound.of_germ (a := p) (lift_preserves F hb G gl)
  filter_upwards [(coord.continuous.tendsto p).eventually ge] with x hx
  rw [realize_apply,hx,he,coord.symm_apply_apply,coord.symm_apply_apply]

/-- Source and target coordinates may independently be changed by any
ambient maps already known to preserve the unknot. -/
theorem chart_preserves (H A D : Space ≃ₜ Space) (a : PreservesRound A) (d : PreservesRound D)
    (F : Base ≃ₜ Base) {B : ℝ} (hb : ∀ z, |(F z).2 - z.2| ≤ B) (p : Space)
    (hp : ∀ᶠ x in 𝓝 p, project (D (H x)) = F (project (A x))) : PreservesRound H := by
  have ge : ∀ᶠ y in 𝓝 (A p), project ((A.symm.trans (H.trans D)) y) = F (project y) := by
    have c : Tendsto A.symm (𝓝 (A p)) (𝓝 p) := by
      simpa using A.symm.continuous.tendsto (A p)
    filter_upwards [c.eventually hp] with y hy
    simpa only [Homeomorph.trans_apply,A.apply_symm_apply] using hy
  have good := (a.comp (germ_preserves _ F hb _ ge)).comp d.symm
  have e : (A.trans (A.symm.trans (H.trans D))).trans D.symm = H := by
    ext; simp [Homeomorph.trans_apply]
  rwa [e] at good

def CylinderPatch (H : Space ≃ₜ Space) : Prop :=
  ∃ (A D : Space ≃ₜ Space) (F : Base ≃ₜ Base) (B : ℝ) (p : Space),
    PreservesRound A ∧ PreservesRound D ∧ (∀ z, |(F z).2 - z.2| ≤ B) ∧
    ∀ᶠ x in 𝓝 p, project (D (H x)) = F (project (A x))

theorem CylinderPatch.preserves {H : Space ≃ₜ Space} (h : CylinderPatch H) : PreservesRound H := by
  obtain ⟨A,D,F,_,p,a,d,hb,hp⟩ := h
  exact chart_preserves H A D a d F hb p hp

theorem main_of_cylinder_patches (patch : ∀ (H : Space ≃ₜ Space) (K : Knot),
    H '' roundCircle = range K.curve → ¬ HasTrefoilHexagon K → CylinderPatch H) :
    MainClaim := by
  apply main_iff_round_images.mpr
  intro H K e no
  rw [← e]
  exact (patch H K e no).preserves

end
end Tame.Cylinder
