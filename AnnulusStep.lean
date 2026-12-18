module

public import CylinderStep
public import AnnulusNest

@[expose] public section

/-!
# From nested plane annuli to shells

Use every positive thickening of a member of the planar family.
Given a spatial neighborhood, compactness first supplies a planar
neighborhood and an upper bound on thickness. Choose the next annulus
in that neighborhood and a thickness strictly below the current one.
-/
namespace Tame.Cylinder
open Set
local notation "P" => (ℝ × ℝ)

def PlanarStep (K : Set P) : Prop :=
  ∃ B : Set (Set P), B.Nonempty ∧
    ∀ S ∈ B, ∀ V : Set P, IsOpen V → K ⊆ V →
      ∃ T ∈ B, K ⊆ interior T ∧ T ⊆ V ∧
        ∃ f : P ≃ₜ P, f '' S = ann 1 ∧ f '' T = ann (1/2)

theorem PlanarStep.lift {K : Set P} (cp : IsCompact K) (step : PlanarStep K) :
    ShellStep (planePoint '' K) := by
  obtain ⟨B,⟨A,ha⟩,next⟩ := step
  let D := {X : Set Space | ∃ S ∈ B, ∃ R : ℝ, 0 < R ∧ thick S R = X}
  have choose (S) (hs : S ∈ B) (R : ℝ) (pos : 0 < R)
      {W : Set Space} (op : IsOpen W) (sub : planePoint '' K ⊆ W) :
      ∃ X ∈ D, planePoint '' K ⊆ interior X ∧ X ⊆ W ∧
        ∃ t : Base → Space, Topology.IsOpenEmbedding t ∧ ChartPatches t ∧
          Shell t (thick S R) X := by
    obtain ⟨V,ov,kv,r,hr,small⟩ := thick_small cp op sub
    obtain ⟨T,ht,kt,tv,f,e,d⟩ := next S hs V ov kv
    let u := min r (R/2)
    have up : 0 < u := lt_min hr (half_pos pos)
    have lt : u < R := (min_le_right _ _).trans_lt (half_lt_self pos)
    have le : u ≤ r := min_le_left _ _
    refine ⟨thick T u,⟨T,ht,u,up,rfl⟩,plane_thick kt up,?_,nest up lt f e d⟩
    intro x hx
    exact small ⟨tv hx.1,(neg_le_neg le).trans hx.2.1,hx.2.2.trans le⟩
  refine ⟨D,?_,?_⟩
  · intro U ou ku
    obtain ⟨X,hx,kx,xu,_⟩ := choose A ha 1 one_pos ou ku
    exact ⟨X,hx,kx,xu⟩
  rintro _ ⟨S,hs,R,pos,rfl⟩ W ow kw
  obtain ⟨X,_,h⟩ := choose S hs R pos ow kw
  exact ⟨X,h⟩

end Tame.Cylinder
