module

public import CylinderBasis
public import PlaneBasisReduction

@[expose] public section

/-!
# Interleaving one shell from each side

Each side first chooses an outer neighborhood. The inner neighborhood
of its shell can be chosen arbitrarily small after the other outer
neighborhood is known. No compatibility between successive shells on
the same side is required.
-/
namespace Tame.Cylinder
open Set Topology

def ShellStep (L : Set Space) : Prop :=
  ∃ B : Set (Set Space),
    (∀ U : Set Space, IsOpen U → L ⊆ U → ∃ V ∈ B, L ⊆ interior V ∧ V ⊆ U) ∧
    ∀ U ∈ B, ∀ W : Set Space, IsOpen W → L ⊆ W →
      ∃ V : Set Space, L ⊆ interior V ∧ V ⊆ W ∧
        ∃ s : Base → Space, IsOpenEmbedding s ∧ ChartPatches s ∧ Shell s U V

theorem shells_of_steps (H : Space ≃ₜ Space) {L : Set Space}
    (src : ShellStep L) (tgt : ShellStep (H '' L)) : HasShells H := by
  obtain ⟨P,p,sp⟩ := src
  obtain ⟨Q,q,sq⟩ := tgt
  obtain ⟨A,pa,la,-⟩ := p univ isOpen_univ (subset_univ _)
  obtain ⟨B,qb,lb,ab⟩ := q (H '' interior A) (H.isOpenMap _ isOpen_interior) (image_mono la)
  rw [H.image_interior] at ab
  obtain ⟨C,lc,bc,s,hs,ps,es⟩ := sp A pa (H ⁻¹' interior B)
    (isOpen_interior.preimage H.continuous) (image_subset_iff.mp lb)
  obtain ⟨D,_,cd,t,ht,pt,et⟩ := sq B qb (H '' interior C)
    (H.isOpenMap _ isOpen_interior) (image_mono lc)
  rw [H.image_interior] at cd
  exact ⟨s,t,hs,ht,ps,pt,interleaved_of_shells (es.map H) et ab
    (image_subset_iff.mpr bc) cd⟩

theorem transfer_by_steps (H : Space ≃ₜ Space) {L : Set Space}
    (src : ShellStep L) (tgt : ShellStep (H '' L)) : PreservesRound H :=
  (shells_of_steps H src tgt).preserves

end Tame.Cylinder

namespace Tame
open Set Cylinder

def PlaneStepClaim : Prop :=
  ∀ C : Set (ℝ × ℝ), IsCompact C → IsConnected C → TwoSides C →
    ShellStep (planePoint '' C)

theorem transfer_of_plane_step (step : PlaneStepClaim) (H : Space ≃ₜ Space) :
    PreservesRound H := by
  obtain ⟨A,C,D,a,k,c,cs,d,q,ds,e⟩ := two_planes H
  have ht := step D d q ds
  rw [← e] at ht
  have r := (transfer_by_steps (H.trans A) (step C k c cs) ht).comp a.symm
  have id : (H.trans A).trans A.symm = H := by ext; simp [Homeomorph.trans_apply]
  rwa [id] at r

theorem main_of_plane_step
    (step : ∀ C : Set (ℝ × ℝ), IsCompact C → IsConnected C → TwoSides C →
      ShellStep (planePoint '' C)) : MainClaim := by
  apply main_iff_round_images.mpr
  intro H K e _
  rw [← e]
  exact transfer_of_plane_step step H

end Tame
