module

public import PlaneAmbient

@[expose] public section

/-!
# Stereographic projection as an ambient chart on a compact subset

After centering the sphere and rotating the pole to the north, project
along rays to a horizontal plane at distance δ below the pole. Cap the
rescaling before reaching the pole, then subtract the inverse height.
-/
namespace Tame.Stereo
open Set Filter Topology Cylinder
noncomputable section
local notation "P" => (ℝ × ℝ)

def project (r δ : ℝ) (x : Space) : P := (δ/(r-x 2)) • (x 0,x 1)

private def height (r δ : ℝ) (u : P) :=
  r*(u.1^2 + u.2^2 - δ^2) / (u.1^2 + u.2^2 + δ^2)

private theorem denom (u : P) {δ : ℝ} (pos : 0 < δ) : 0 < u.1^2 + u.2^2 + δ^2 :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos pos 2)

private theorem height_project {r δ : ℝ} (pos : 0 < δ) {x : Space}
    (hx : ‖x‖ = r) (below : x 2 < r) : height r δ (project r δ x) = x 2 := by
  have eq := norm_sq x
  rw [hx] at eq
  let u := project r δ x
  have fact : (u.1^2 + u.2^2) * (r - x 2) = δ^2 * (r + x 2) := by
    change ((δ / (r - x 2) * x 0)^2 + (δ / (r - x 2) * x 1)^2) * (r - x 2) = _
    have nz := (sub_pos.mpr below).ne'
    field_simp
    nlinarith
  rw [height,div_eq_iff (denom _ pos).ne']
  change r*(u.1^2 + u.2^2 - δ^2) = x 2 * (u.1^2 + u.2^2 + δ^2)
  linarith only [fact]

theorem project_ambient (r : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ A : Space ≃ₜ Space, PreservesRound A ∧
      ∀ x : Space, ‖x‖ = r → δ ≤ r-x 2 → A x = planePoint (project r δ x) := by
  let a := fun z => δ / max δ (r-z)
  have ca : Continuous a := continuous_const.div
    (continuous_const.max (continuous_const.sub continuous_id))
      (fun _ => (pos.trans_le (le_max_left _ _)).ne')
  have pa : ∀ z, 0 < a z := fun _ => div_pos pos (pos.trans_le (le_max_left _ _))
  have fixed (z : ℝ) (hz : z > r) : a z = 1 := by
    unfold a
    rw [max_eq_left (by linarith),div_self pos.ne']
  have ch : Continuous (height r δ) := by
    unfold height
    exact (continuous_const.mul
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub continuous_const)).div
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const)
      fun x => (denom x pos).ne'
  refine ⟨_,(dilate_preserves a ca pa r fixed).comp (lower_preserves _ ch),?_⟩
  intro x hx hd
  have he : dilate a ca pa (coord x) = (project r δ x,x 2) := by
    change (a (x 2) • (x 0,x 1), x 2) = _
    rw [show a (x 2) = δ / (r-x 2) by unfold a; rw [max_eq_right hd]]
    rfl
  rw [Homeomorph.trans_apply,realize_apply,realize_apply,coord.apply_symm_apply,he]
  change coord.symm (project r δ x,x 2 - 1 * height r δ (project r δ x)) = _
  rw [one_mul,height_project pos hx (by linarith),sub_self]
  rfl

theorem orient_ambient (R : Space ≃ₗᵢ[ℝ] Space) (c : Space) :
    ∃ B : Space ≃ₜ Space, PreservesRound B ∧ ∀ x, B x = R (x-c) := by
  let F := Homeomorph.addLeft (-c)
  have af : PreservesRound F := PreservesRound.affine_patch F 0
    (ContinuousLinearEquiv.refl ℝ Space) (-c) (Eventually.of_forall (fun x => add_comm (-c) x))
  refine ⟨_,af.comp (PreservesRound.linear R.toContinuousLinearEquiv),?_⟩
  intro x
  change R (-c + x) = _
  rw [neg_add_eq_sub]

end
end Tame.Stereo
