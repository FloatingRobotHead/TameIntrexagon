module

public import LocallyProjectedIntrexagon
public import RoundTriangle

@[expose] public section

/-! # The exact remaining problem for the ambient-isotopy statement

The transfer theorem need only apply to the image of the round circle
when the original parametrized image has no trefoil hexagon. Even for
such a homeomorphism, finding any one auxiliary unknot that it sends
to an unknot is sufficient. This formulation has no tameness hypothesis.
-/
namespace Tame
open Set

theorem main_iff_round_images :
    MainClaim ↔ ∀ (H : Space ≃ₜ Space) (K : Knot), H '' roundCircle = range K.curve →
      ¬ HasTrefoilHexagon K → IsUnknot (range K.curve) := by
  constructor
  · intro claim H K e no
    have h : HomeomorphicCircle (range K.curve) := by
      refine ⟨H.symm,?_⟩
      rw [← e,image_image,show (fun x => H.symm (H x)) = id from funext H.symm_apply_apply,
        image_id]
    exact Classical.byContradiction fun ne => no (claim K h.tame ne)
  intro images K tame ne
  by_contra no
  have h : HomeomorphicCircle (range K.curve) :=
    Classical.byContradiction fun nh => no (tame_intrexagon_of_no_homeomorphism tame nh)
  obtain ⟨F,e⟩ := h
  apply ne
  apply images F.symm K _ no
  rw [← e,image_image,show (fun x => F.symm (F x)) = id from funext F.symm_apply_apply,
    image_id]

theorem main_iff_one_auxiliary_loop :
    MainClaim ↔ ∀ (H : Space ≃ₜ Space) (K : Knot), H '' roundCircle = range K.curve →
      ¬ HasTrefoilHexagon K → ∃ S : Set Space, IsUnknot S ∧ IsUnknot (H '' S) := by
  rw [main_iff_round_images]
  constructor
  · intro images H K e no
    exact ⟨roundCircle,AmbientIsotopic.refl _,by rw [e]; exact images H K e no⟩
  intro aux H K e no
  rw [← e]
  exact (preservesRound_iff_common_loop H).mpr (aux H K e no)

end Tame
