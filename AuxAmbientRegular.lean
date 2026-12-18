module

public import AmbientTransfer
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

/-!
# Transferring the unknot through a change of coordinates

At a single point of differentiability with invertible derivative, the scaled
homeomorphisms have a joint continuous limit.  The inverse maps have the same
property at the image point.  This gives an ambient isotopy even if the map
is very irregular everywhere else.  No regularity is required of the knot.

The results also apply to finite compositions of such changes of coordinates.
In particular they apply to every factor that is the identity on some open
ball, as in the stable homeomorphism theorem.  No stable factorization of an
arbitrary homeomorphism is assumed here as a theorem.
-/
set_option maxHeartbeats 400000

namespace Tame
open Filter Set Topology
noncomputable section

namespace PreservesRound

theorem linear (A : Space ≃L[ℝ] Space) : PreservesRound A.toHomeomorph := by
  let B := (toR3L.symm.trans A).trans toR3L
  have h := WeakSakuma.Ambient.ellipse_round B.toLinearEquiv.toLinearMap
    (fun x _ he => B.injective (he.trans (map_zero B).symm))
  apply isUnknot_of_toR3
  rw [← toR3_round,image_image] at h
  rw [image_image]
  convert h using 1
  · apply image_congr
    intro x _
    change toR3L (A x) = toR3L (A (toR3L.symm (toR3L x)))
    rw [toR3L.symm_apply_apply]
  exact toR3_round.symm

private theorem translate (a : Space) (S : Set Space) :
    AmbientIsotopic S ((fun x => a + x) '' S) := by
  refine ⟨fun t => Homeomorph.addLeft (t.val • a),?_,?_,?_,?_⟩
  · change Continuous (fun z : Time × Space => z.1.val • a + z.2)
    fun_prop
  · change Continuous (fun z : Time × Space => -(z.1.val • a) + z.2)
    fun_prop
  · intro x
    change (0:ℝ) • a + x = x
    simp
  · apply image_congr
    intro x _
    change (1:ℝ) • a + x = _
    simp

variable (H : Space ≃ₜ Space) (a : Space) (A : Space ≃L[ℝ] Space)

private def scale (t : Time) (x : Space) :=
  A x + (t.val)⁻¹ • (H (a + t.val • x) - H a - A (t.val • x))

private theorem scale_zero (x : Space) : scale H a A 0 x = A x := by simp [scale]

private theorem scale_pos (t : Time) (ht : t.val ≠ 0) (x : Space) :
    scale H a A t x = t.val⁻¹ • (H (a + t.val • x) - H a) := by
  rw [scale,map_smul,smul_sub,inv_smul_smul₀ ht,add_sub_cancel]

private theorem scale_cont (d : HasFDerivAt H A.toContinuousLinearMap a) :
    Continuous (fun p : Time × Space => scale H a A p.1 p.2) := by
  let g (p : Time × Space) := a + p.1.val • p.2
  let e (p : Time × Space) :=
    p.1.val⁻¹ • (H (g p) - H a - A (p.1.val • p.2))
  have c : Continuous g := by unfold g; fun_prop
  suffices h : Continuous e from (A.continuous.comp continuous_snd).add h
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1.val = 0
  · have gp : g p = a := by simp [g,hp]
    have ep : e p = 0 := by simp [e,hp]
    have tg : Tendsto g (𝓝 p) (𝓝 a) := by rw [← gp]; exact c.continuousAt
    have tx : Tendsto (fun r : Time × Space => r.2) (𝓝 p) (𝓝 p.2) :=
      continuous_snd.continuousAt
    have eq := tx.norm.mul ((hasFDerivAt_iff_tendsto.mp d).comp tg)
    rw [mul_zero] at eq
    rw [ContinuousAt,ep,tendsto_zero_iff_norm_tendsto_zero]
    apply eq.congr'
    filter_upwards with z
    dsimp only [Function.comp_apply,g,e,ContinuousLinearEquiv.coe_coe]
    rw [add_sub_cancel_left,norm_smul,norm_smul,norm_inv]
    by_cases hz : z.2 = 0
    · simp [hz]
    rw [mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
  have c1 : ContinuousAt (fun z : Time × Space => z.1.val⁻¹) p :=
    (continuous_fst.subtype_val.continuousAt).inv₀ hp
  exact c1.smul (show Continuous (fun z : Time × Space =>
    H (g z) - H a - A (z.1.val • z.2)) from by fun_prop).continuousAt

private theorem scale_left (t : Time) (x : Space) :
    scale H.symm (H a) A.symm t (scale H a A t x) = x := by
  by_cases ht : t.val = 0
  · have eq : t = 0 := Subtype.ext ht
    rw [eq,scale_zero,scale_zero,A.symm_apply_apply]
  rw [scale_pos _ _ _ _ ht,scale_pos _ _ _ _ ht,smul_inv_smul₀ ht,add_sub_cancel,
    H.symm_apply_apply,H.symm_apply_apply,add_sub_cancel_left,inv_smul_smul₀ ht]

private theorem scale_right (t : Time) (x : Space) :
    scale H a A t (scale H.symm (H a) A.symm t x) = x := by
  simpa using scale_left H.symm (H a) A.symm t x

/-- A single invertible first derivative at an arbitrary point suffices. -/
theorem regular (d : HasFDerivAt H A.toContinuousLinearMap a) : PreservesRound H := by
  have d' : HasFDerivAt H.symm A.symm.toContinuousLinearMap (H a) := by
    apply HasFDerivAt.of_local_left_inverse (f := H) (g := H.symm) (f' := A) H.symm.continuous.continuousAt
    · rwa [H.symm_apply_apply]
    exact Eventually.of_forall H.apply_symm_apply
  have c := scale_cont H a A d
  have c' := scale_cont H.symm (H a) A.symm d'
  let B (t : Time) : Space ≃ₜ Space :=
    { toFun := scale H a A t
      invFun := scale H.symm (H a) A.symm t
      left_inv := scale_left H a A t
      right_inv := scale_right H a A t
      continuous_toFun := by
        have hh := c.comp (show Continuous (fun x : Space => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh
      continuous_invFun := by
        have hh := c'.comp (show Continuous (fun x : Space => (t,x)) from continuous_const.prodMk continuous_id)
        exact hh }
  have iso : AmbientIsotopic (A '' roundCircle) ((B 1) '' roundCircle) := by
    refine ⟨fun t => A.symm.toHomeomorph.trans (B t),?_,?_,?_,?_⟩
    · change Continuous (fun p : Time × Space => scale H a A p.1 (A.symm p.2))
      have hh := c.comp (show Continuous (fun p : Time × Space => (p.1,A.symm p.2)) from
        continuous_fst.prodMk (A.symm.continuous.comp continuous_snd))
      exact hh
    · change Continuous (fun p : Time × Space => A (scale H.symm (H a) A.symm p.1 p.2))
      exact A.continuous.comp c'
    · intro x
      exact (scale_zero H a A (A.symm x)).trans (A.apply_symm_apply x)
    rw [image_image]
    apply image_congr
    intro x _
    change B 1 (A.symm (A x)) = _
    rw [A.symm_apply_apply]
  have h := (translate a roundCircle).conjugate H
  refine h.trans ((translate (-(H a)) _).trans ?_)
  have e : (fun x => -H a + x) '' (H '' ((fun x => a + x) '' roundCircle)) =
      (B 1) '' roundCircle := by
    rw [image_image,image_image]
    apply image_congr
    intro x _
    change -H a + H (a + x) = scale H a A 1 x
    rw [scale_pos _ _ _ _ (by simp)]
    simp [sub_eq_neg_add]
  rw [e]
  exact iso.symm.trans (linear A)


theorem affine_patch (b : Space) (eq : H =ᶠ[𝓝 a] fun x => A x + b) : PreservesRound H :=
  regular H a A ((A.hasFDerivAt.add_const b).congr_of_eventuallyEq eq)

theorem fixed_patch (eq : H =ᶠ[𝓝 a] id) : PreservesRound H :=
  regular H a (ContinuousLinearEquiv.refl ℝ Space)
    ((hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq eq)

theorem compact_support (hc : HasCompactSupport (fun x => H x - x)) :
    PreservesRound H := by
  obtain ⟨p,hp⟩ := nonempty_compl.mpr hc.isCompact.ne_univ
  apply fixed_patch H p
  filter_upwards [hc.isCompact.isClosed.isOpen_compl.mem_nhds hp] with x hx
  apply sub_eq_zero.mp
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support (fun y => H y - y) from h))

theorem refl : PreservesRound (Homeomorph.refl Space) := by
  unfold PreservesRound
  change IsUnknot (id '' roundCircle)
  rw [image_id]
  exact AmbientIsotopic.refl _

end PreservesRound

/-- Stable homeomorphisms are finite products of homeomorphisms
that fix a nonempty open set pointwise. -/
inductive StableHomeomorph : (Space ≃ₜ Space) → Prop
  | fixed (H : Space ≃ₜ Space) (a : Space) (eq : H =ᶠ[𝓝 a] id) : StableHomeomorph H
  | comp {H J : Space ≃ₜ Space} (h : StableHomeomorph H) (j : StableHomeomorph J) :
      StableHomeomorph (H.trans J)

theorem StableHomeomorph.preserves {H : Space ≃ₜ Space} (h : StableHomeomorph H) :
    PreservesRound H := by
  induction h with
  | fixed H a e => exact PreservesRound.fixed_patch H a e
  | comp _ _ ih ij => exact ih.comp ij

/-- This also covers orientation reversing maps, by allowing a linear
factor before the stable factors. -/
theorem preserves_of_stable_after_linear {H : Space ≃ₜ Space}
    (A : Space ≃L[ℝ] Space) (h : StableHomeomorph (A.toHomeomorph.trans H)) :
    PreservesRound H := by
  have e := (PreservesRound.linear A).symm.comp h.preserves
  have eq : A.toHomeomorph.symm.trans (A.toHomeomorph.trans H) = H := by
    ext x
    simp [Homeomorph.trans_apply]
  rwa [eq] at e

/-- Explicit remaining topological input for the factorization route.
No instance of this proposition is postulated. -/
def StableUpToLinear : Prop :=
  ∀ H : Space ≃ₜ Space, ∃ A : Space ≃L[ℝ] Space, StableHomeomorph (A.toHomeomorph.trans H)

theorem StableUpToLinear.preserves (h : StableUpToLinear) (H : Space ≃ₜ Space) :
    PreservesRound H := by
  obtain ⟨A,hA⟩ := h H
  exact preserves_of_stable_after_linear A hA

end
end Tame
