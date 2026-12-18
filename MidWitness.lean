module
public import ArrRayInj
public import NormalDir

/-!
# The support of the midpoint and the boundary of a link

Any representative of a face of the link detects whether it lies on
the boundary. An interior midpoint excludes both ends of its edge
from appearing together in the support of a boundary point.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

def bound : Set ↥A.K.points := {x | A.point x.val ∉ interior A.region}

variable {i w : A.V}

theorem bound_iff {p : ↥(cone A.K i w)} {y : ↥A.K.points} (hy : showsFace i w p.val y.val) :
    p ∈ coneBoundary A.bound i w ↔ y ∈ A.bound := by
  constructor
  · rintro ⟨x,hx,showx⟩
    exact A.boundary_faces x y hx (fun j h => (hy j).mpr ((showx j).mp h))
  exact fun h => ⟨y,h,hy⟩

theorem mid_rep (ne : i ≠ w) (h : (cone A.K i w).Nonempty) :
    ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val := by
  classical
  obtain ⟨t,mem,f⟩ := (A.restore_near ne (cone_zero ne h) 0).exists
  refine ⟨⟨_,mem⟩,?_,f⟩
  exact (A.restore_formula i w 0 t 0).trans (by simp [point])

theorem mid_interior (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (hi : A.mid i w ∈ interior A.region) :
    ∀ y ∈ A.bound, y.val i = 0 ∨ y.val w = 0 := by
  obtain ⟨u,eq,f⟩ := A.mid_rep ne h
  intro y hy
  by_contra! a
  apply A.boundary_faces y u hy _ (eq.symm ▸ hi)
  intro j hj
  exact (f j).mpr ⟨fun e => a.1 (e ▸ hj),fun e => a.2 (e ▸ hj),rfl⟩

end
end WeakSakuma.Arrangement
end
