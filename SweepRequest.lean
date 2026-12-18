module

public import SweepCone
public import HitTargets

@[expose] public section

/-!
# Actual stations and signed endpoints of a sweep

Each field is sampled at its own station over the common base. The leading
angular index of a late record is exactly the mixed contact, whose physical
height sign is the negative of its angular sign.
-/
namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem sweep_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P)
    (rev : Bool) (f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ)
    (cf : ∀ i, Continuous (f i)) :
    ∃ z : (A.test m n k).S,
    ∃ hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)),
    ∃ (b : Bool) (x y : ℝ), A.mark z b < A.mark z (!b) ∧
      NearAxis ((A.test m n k).unsigned z.val) b x y ∧
      (A.test m n k).sweepHit E z rev x y
        (f (!rev) (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf (!rev) z))
        (f rev (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z)) := by
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have hs : 0 < D.σ := A.control.pos.2.1.trans_eq (A.control.common (cell m n k)).2.1.symm
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  obtain ⟨N,reach⟩ := (D.axis_fields reg hs h).exists
  obtain ⟨z,hz,b,lt,ax,hit⟩ := reach f cf
  refine ⟨z,hz,b,_,_,lt,ax,?_⟩
  cases rev <;> exact hit

theorem LateRecord.sweep_side {A : ScaleArray K L} {E : PlaneEquation A.P} {rev : Bool}
    {u : ℝ} {m n k : ℕ} {i j : Fin 6} {z : (A.test m n k).S}
    (h : A.LateRecord E rev u i j z) :
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-u) := by
  have zero := h.2.2.1
  cases rev
  · change i = 0 at zero
    simpa [zero,sweepAxis,Model.orient] using h.1.2.2.1
  · have mir : ∀ l, mirrorLabel l = 0 ↔ l = 5 := by decide
    have eq : j = 5 := (mir j).mp zero
    simpa [eq,sweepAxis,Model.orient] using h.1.2.2.2

end
end Tame.Ray.Box.ScaleArray
