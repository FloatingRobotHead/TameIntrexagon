module

public import PairLift
public import PairStraight
public import PairCoordinates

@[expose] public section

/-!
# Injective projection of a continuous closed curve

A shear assigns a common height parameter to the two halves of the
curve. Centering, rotating, and rescaling the two points in each
intermediate slice gives an ambient isotopy to a round circle.
-/
namespace Tame.PairArc
open Set
noncomputable section

theorem Motion.pull {S T : Set Space} (h : Motion (coordinates '' S) (coordinates '' T)) :
    AmbientIsotopic S T := by
  obtain ⟨F,cf,ci,id0,im⟩ := h
  let G (s : Time) := (coordinates.trans (F s)).trans coordinates.symm
  refine ⟨G,coordinates.symm.continuous.comp
      (cf.comp (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd))),
    coordinates.symm.continuous.comp
      (ci.comp (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd))),?_,?_⟩
  · intro x
    change coordinates.symm (F 0 (coordinates x)) = x
    rw [id0,coordinates.symm_apply_apply]
  apply Set.image_injective.mpr coordinates.injective
  rw [← im,image_image,image_image]
  exact image_congr fun _ _ => coordinates.apply_symm_apply _

theorem projected_loop (u : ℝ → Space) (cu : Continuous u) (per : Function.Periodic u 1)
    (inj : InjOn (fun t => (⟨u t 1,u t 2⟩ : ℂ)) (Ico (0:ℝ) 1)) : IsUnknot (range u) := by
  have cyc : Function.Periodic (coordinates ∘ u) 1 := fun t => congrArg coordinates (per t)
  obtain ⟨f,g,cf,cg,nz,m⟩ := lift_graph (coordinates ∘ u) (coordinates.continuous.comp cu) cyc inj
  apply Motion.pull
  rw [coordinates_circle,← range_comp]
  exact m.trans (straighten f g cf cg nz)

end
end Tame.PairArc
