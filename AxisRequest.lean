module

public import AxisSigns
public import PicEqRequest

@[expose] public section

/-! Apply the exponential displacement on a specified component before
choosing the record. Both signed contacts arise from that same record. -/
namespace Tame.Ray.Box.ScaleArray
open Set
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem axis_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P) :
    ∃ z : (A.test m n k).S, ∃ (rev : Bool) (i j : Fin 6),
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
      A.mark z rev < A.mark z (!rev) ∧ i < j ∧
      (A.test m n k).side E.H E.d z.val i
        ((if rev ∧ j ≠ 5 then -(1:ℝ) else 1) * Model.orient i) ∧
      (A.test m n k).side E.H E.d z.val j
        ((if ¬ rev ∧ i ≠ 0 then -(1:ℝ) else 1) * Model.orient j) := by
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have hs : 0 < D.σ := A.control.pos.2.1.trans_eq (A.control.common (cell m n k)).2.1.symm
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  obtain ⟨z,inside,rev,x,y,lt,ax,hit⟩ := D.near_axis reg hs h 1
  obtain ⟨i,j,ij,si,sj⟩ := D.axis_signs reg h z inside one_ne_zero ax hit
  exact ⟨z,rev,i,j,inside,lt,ij,si,sj⟩

end
end Tame.Ray.Box.ScaleArray
