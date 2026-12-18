module

public import HitUnavoidable
public import HitField

@[expose] public section

/-!
# Both signed targets in a single component of spatial hits

The seam condition makes the sign of a spatial hit a continuous
station field. Testing this field gives the assigned target for each
clopen partition of the hit set.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

theorem FieldRecords.same_component (R : A.FieldRecords E rev m n k) (seam : A.Seamed) :
    ∃ x ∈ A.target E rev 1 m n k, ∃ y ∈ A.target E rev (-1) m n k,
      y ∈ connectedComponentIn (A.allHits rev m n k) x := by
  apply common_hit_component (A.allHits rev m n k) (fun a => A.target E rev a m n k)
    (A.hits_compact rev m n k) (fun a => (A.target_compact E rev a m n k).isClosed)
  intro f cf sign
  obtain ⟨g,cg,eq⟩ := A.field_on_hits m n k rev (seam m n k) f cf
  have mem (z : (A.test m n k).S)
      (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
      A.hitPoint rev z ∈ A.allHits rev m n k := ⟨z,inside,rfl⟩
  obtain ⟨z,inside,i,j,a,ha,_,r⟩ := R g cg (by
    intro z h
    dsimp only
    rw [eq z h]
    exact sign _ (mem z h))
  refine ⟨A.hitPoint rev z,mem z inside,?_⟩
  have val : a = f (A.hitPoint rev z) := ha.trans (eq z inside)
  rw [← val]
  exact r.target_mem

end
end Tame.Ray.Box.ScaleArray
