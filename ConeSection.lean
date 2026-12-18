module

public import JointData

@[expose] public section

/-!
# Identifying the plane of a universal component

A marked record has a unique listed plane through its four vertices,
even in the collinear case. Once identified, the plane is constant on
the entire component of physical frames.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem base_in_section (A : D.Planes) (x : D.B) :
    x.val ∈ InSection K (A.P x) := by
  rcases x with ⟨_,_,⟨z,hz,rfl⟩,rfl⟩
  have on := A.on ⟨z,hz⟩
  intro j
  refine ⟨vertices_mem K D.w z.1 j,?_⟩
  fin_cases j
  · exact on 0
  · exact on 1
  · exact on 3
  · exact on 4

theorem universal_in_plane (m : Marked D) (A : D.Planes)
    {P : Set Space} (hp : P ∈ Support.planes K) {b : D.B} (hb : b.val ∈ InSection K P)
    (hw : D.Works (D.accepts A) b) :
    (∃ eqn : PlaneEquation P, D.Universal b P eqn) ∧
      ∀ x ∈ connectedComponent b, (x : D.B).val ∈ InSection K P := by
  have same : A.P b = P := by
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := b.property
    obtain ⟨f,_,_,att,_⟩ := m.reg.lab
    let x : ↥(Prod.fst '' D.S) := ⟨z.1,mem_image_of_mem _ hz⟩
    have identify (Q : Set Space) (listed : Q ∈ Support.planes K) (on : b.val ∈ InSection K Q) :
        f x = Q := by
      apply attached_eq_of_grid (m.reg.good _ hz) (m.one _ hz) (att x) listed
      intro j
      rw [e]
      exact (on j).2
    exact (identify _ (A.planes b) (D.base_in_section A b)).symm.trans (identify _ hp hb)
  rw [← same]
  refine ⟨⟨A.eqn b,D.universal_of_works A hw⟩,?_⟩
  intro x hx
  rw [← D.lc_component A.lc hx]
  exact D.base_in_section A x

end
end Tame.Ray.Box.ConeTest
