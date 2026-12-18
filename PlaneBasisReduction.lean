module

public import CylinderBasis
public import PlaneTransport
public import PlaneSphereChart

@[expose] public section

/-! The remaining neighborhood construction concerns a single compact
subset of a fixed coordinate plane. All transitions between the two
different embeddings are handled by the cylinder and separation arguments. -/
namespace Tame
open Set Cylinder
noncomputable section
local notation "P" => (ℝ × ℝ)

/-- Exactly two complementary path components. -/
def TwoSides (C : Set P) : Prop :=
  ∃ a b : P, a ∉ C ∧ b ∉ C ∧ ¬JoinedIn Cᶜ a b ∧
    ∀ z ∉ C, JoinedIn Cᶜ a z ∨ JoinedIn Cᶜ b z

/-- This is a sufficient planar neighborhood lemma, stated separately
from the knot theorem. It is not assumed in the definition of tameness. -/
def PlaneBasisClaim : Prop :=
  ∀ C : Set P, IsCompact C → IsConnected C → TwoSides C → TorusBasis (planePoint '' C)

theorem two_planes (H : Space ≃ₜ Space) :
    ∃ (A : Space ≃ₜ Space) (C D : Set P), PreservesRound A ∧
      IsCompact C ∧ IsConnected C ∧ TwoSides C ∧ IsCompact D ∧ IsConnected D ∧ TwoSides D ∧
      (H.trans A) '' (planePoint '' C) = planePoint '' D := by
  obtain ⟨C,D,k,c,ha,hb,sep,two,d,e,A,a,eq⟩ := plane_common_separator H
  have ds : TwoSides D := plane_two_transport k d ha hb sep two e
  have dc : IsConnected D := by
    letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp c
    letI : ConnectedSpace D := e.surjective.connectedSpace e.continuous
    exact isConnected_iff_connectedSpace.mpr inferInstance
  refine ⟨A,C,D,a,k,c,⟨_,_,ha,hb,sep,two⟩,d,dc,ds,?_⟩
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(e ⟨x,hx⟩).property,(eq ⟨x,hx⟩).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
    refine ⟨planePoint z,mem_image_of_mem _ z.property,?_⟩
    exact (eq z).trans (congrArg (fun w : D => planePoint w.val) hz)

theorem transfer_of_plane_basis (basis : PlaneBasisClaim) (H : Space ≃ₜ Space) :
    PreservesRound H := by
  obtain ⟨A,C,D,a,k,c,cs,d,q,ds,e⟩ := two_planes H
  have b := basis C k c cs
  have b' := basis D d q ds
  rw [← e] at b'
  have r := (transfer_by_bases (H.trans A) b b').comp a.symm
  have id : (H.trans A).trans A.symm = H := by ext; simp [Homeomorph.trans_apply]
  rwa [id] at r

theorem main_of_plane_basis (basis : PlaneBasisClaim) : MainClaim := by
  apply main_iff_round_images.mpr
  intro H K e _
  rw [← e]
  exact transfer_of_plane_basis basis H

end
end Tame
