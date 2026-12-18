module

public import CommonRecord

@[expose] public section

/-!
# The three distinguished points of a marked common-section record

Both selected labels are active. Sparsity therefore puts the far frame
point in the interior of the plane section, including for reversed order.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P}

theorem Marked.data {rev : Bool} {z : (A.test m n k).S} (h : Marked A E rev z)
    (same : A.I = A.J) :
    let t := A.clock6 z
    let r := if rev then t 4 else t 3
    let u := if rev then t 0 else t 1
    let v := if rev then t 5 else t 2
    K.curve r ∈ A.I ∧ K.curve r ∉ K.activeImage A.P ∧ K.curve u ∈ A.I ∧
      Incoming K E.H E.d u (!rev) ∧ K.curve v ∉ A.I ∧ K.curve v ∈ A.P ∧
      Access K E (-1) (K.curve v) := by
  have hp := listed_closed A.pin.listed
  cases rev
  · simp only [Marked,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨⟨hz,_,sv,su⟩,inc,off,_⟩ := h
    obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 z hz
    obtain ⟨_,u,w,_⟩ := A.pin.ends _ _ hz
    rw [← same] at w
    have inactive := sp 2 1 3 (by decide) (by decide) (by decide)
      (side_active hp E (on 2) sv) (side_active hp E (on 1) su)
    refine ⟨w,inactive,u,inc,off,on 2,?_⟩
    rw [side_iff_access] at sv
    simpa [Model.orient, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sv
  simp only [Marked,↓reduceIte] at h
  obtain ⟨⟨hz,_,sa,sd⟩,inc,off,_⟩ := h
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 z hz
  obtain ⟨a,_,_,p⟩ := A.pin.ends _ _ hz
  rw [← same] at p
  have inactive := sp 0 5 4 (by decide) (by decide) (by decide)
    (side_active hp E (on 0) sa) (side_active hp E (on 5) sd)
  refine ⟨p,inactive,a,inc,off,on 5,?_⟩
  rw [side_iff_access] at sd
  simpa [Model.orient, ScaleArray.clock6, ConeTest.time, modelToCyclic] using sd

end
end Tame.Ray.Box.Common
