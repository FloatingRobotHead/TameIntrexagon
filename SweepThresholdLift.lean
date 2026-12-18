module

public import SweepThresholdRear
public import SweepThresholdLimit
public import SweepRearGrowth

@[expose] public section

/-! Normalized representatives for all alternating records. The
physical rear interval has the same endpoints after reorientation. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Topology Filter
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

structure Lifted (A : ScaleArray K L) (m : ℕ) (rev : Bool) (P : Space) (u : Fin 6 → ℝ) : Prop where
  ord : if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1
  bounds : ∀ i, u i ∈ Icc (0:ℝ) 2
  first : K.curve (u 0) ∈ A.I
  last : K.curve (u 5) = P
  arc : ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J
  growth : ∃ b : LineParam, increase K b (min (u 2) (u 3))
      (max (u 2) (u 3) - min (u 2) (u 3)) ∈ Icc (rate A.H m / 2) (2 * rate A.H m)

theorem Alternating.lifted {p z : (A.test m n k).S}
    (a : Alternating A E rev t y p z) (h : Persistent A E rev x y s t) :
    ∃ u : Fin 6 → ℝ, Lifted A m rev (point K rev t) u ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = ((A.test m n k).base z).val (if rev then 2 else 3) ∧
      K.curve (u 3) = ((A.test m n k).base z).val (if rev then 3 else 2) ∧
      K.curve (u 4) = A.hitPoint rev z ∧
      K.curve (u 5) = point K rev t := by
  obtain ⟨u,ord,e,q,w,g,d,b,e₀,_,e₂,e₃,_⟩ := a.ordered_normal h
  obtain ⟨hi,_,hj,hj'⟩ := A.pin.ends _ _ a.last
  have first : K.curve (u 0) ∈ A.I := e.symm ▸ hi
  have rear : K.curve (u 2) ∈ A.J ∧ K.curve (u 3) ∈ A.J := by
    rw [w,g]
    cases rev
    · exact ⟨hj',hj⟩
    exact ⟨hj,hj'⟩
  refine ⟨u,⟨ord,?_,first,b,h.arm.rear ord first rear.1 rear.2,?_⟩,e,q,w,g,d,b⟩
  · intro i
    have start : A.clock6 z 0 ∈ Icc (0:ℝ) 1 := z.val.1.1.1.property
    cases rev
    · have l := (show StrictAnti u from ord.1).antitone (show i ≤ 5 from Fin.le_last _)
      have r := (show StrictAnti u from ord.1).antitone (show 0 ≤ i from Fin.zero_le _)
      have span : u 0 < u 5 + 1 := ord.2
      change u 0 = A.clock6 z 0 + 1 at e₀
      constructor <;> linarith only [l,r,span,e₀,start.1,start.2]
    have l := (show StrictMono u from ord.1).monotone (show 0 ≤ i from Fin.zero_le _)
    have r := (show StrictMono u from ord.1).monotone (show i ≤ 5 from Fin.le_last _)
    have span : u 5 < u 0 + 1 := ord.2
    change u 0 = A.clock6 z 0 + 0 at e₀
    constructor <;> linarith only [l,r,span,e₀,start.1,start.2]
  have lt : A.clock6 z 3 < A.clock6 z 4 :=
    ((A.control.marked _).reg.real z.val z.property).fit.order (by decide : (3 : Fin 6) < 4)
  rw [e₂,e₃]
  cases rev <;> simpa only [Bool.false_eq_true,↓reduceIte,min_eq_left lt.le,
    min_eq_right lt.le,max_eq_right lt.le,max_eq_left lt.le] using A.rear_growth z

end
end Tame.Ray.Box.Mixed.Sweep
