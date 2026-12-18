module

public import StrongPatchDef

@[expose] public section

/-!
# The chart also preserves vertices of shifted solutions

A chart works for every physical field. If the vertices changed, one
could change the value of the field at the image frame alone. Both
image equations would still have to hold, an impossibility.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot}

theorem Chart.shifted_vertices {D R : ConeTest K} (c : Chart D R) {F : Field}
    {x : TestPoint D.τ} (h : x ∈ D.shifted F 1) :
    vertices K R.w (c.f x).1 = vertices K D.w x.1 := by
  classical
  by_contra ne
  obtain ⟨v,hv⟩ := exists_ne (0 : Space)
  let G : Field := fun i p => if p.1 = vertices K D.w x.1 then F i p else F i p + v
  have g : x ∈ D.shifted G 1 := replaceField h (fun _ _ => (if_pos rfl).symm)
  have a := (c.moved F 1 x h).2.2.2.2.2.1
  have b := (c.moved G 1 x g).2.2.2.2.2.1
  have eq := b.trans a.symm
  simp only [ConeTest.moved,one_smul,G,if_neg ne,sub_right_inj] at eq
  exact hv (add_eq_left.mp eq)

end
end Tame.Ray.Box.ConeTest
