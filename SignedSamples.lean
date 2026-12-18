module

public import FiveSample
public import AxisCluster
public import SignAxis

@[expose] public section

/-! Two requests on one and the same array of tests. Opposite entries
decide the final signs. Rapidly decreasing positive entries decide the
initial signs. The nearer station determines which arm to read. -/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {P I J : Set Space} {L : Set (Set Space)}
    {E : PlaneEquation P} {p : Fin 5 → ℝ} {i j : Fin 6} {rev : Bool} {u v : ℝ}

namespace FiveSample

theorem flip (s : FiveSample K I J E rev p i j u v) :
    FiveSample K I J E.flip rev p i j (-u) (-v) := by
  refine ⟨s.lt,s.front,s.rear,s.first,s.last,s.turn,s.order,
    fun k => congrArg Neg.neg (s.plane k),s.pen,?_,?_,?_,?_⟩
  · intro M off U hU
    obtain ⟨w,h,hi,hj,inP,good⟩ :=
      s.approx M (fun eq => off (congrArg Neg.neg eq)) U hU
    exact ⟨w,h,hi,hj,fun k => congrArg Neg.neg (inP k),good⟩
  · refine s.si.mono fun x hx => ?_
    change 0 < -u * Model.orient i * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · refine s.sj.mono fun x hx => ?_
    change 0 < -v * Model.orient j * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · intro hi
    obtain ⟨x,hx,neg⟩ := s.start hi
    refine ⟨x,hx,?_⟩
    change 0 < - -u * (-E.H (K.curve x) - -E.d)
    linarith only [neg]

theorem start_neg (s : FiveSample K I J E rev p i j 1 v) (hi : i = 1) :
    ∃ x ∈ uIoo (p 0) (p 2), E.H (K.curve x) < E.d := by
  obtain ⟨x,hx,h⟩ := s.start hi
  exact ⟨x,hx,by linarith only [h]⟩

theorem block_end (s : FiveSample K I J E rev p i j 1 (-1))
    (no : ¬ HasTrefoilHexagon K) (out : K.curve (p 0) ∉ J) :
    ¬ ArmEnd K E.H E.d J rev := by
  intro endSign
  exact sign_table_exclude s.lt s.front s.rear (by simpa only [one_mul] using s.si)
    (by simpa only [neg_one_mul] using s.sj) no s.order s.approx s.start_neg
    endSign s.turn out s.last

theorem block_start (s : FiveSample K I J E rev p i j 1 (if i = 0 then 1 else -1))
    (no : ¬ HasTrefoilHexagon K) (out : K.curve (p 2) ∉ I) :
    ¬ ArmEnd K E.H E.d I (!rev) := by
  intro endSign
  exact sign_axis_exclude s.lt s.front s.rear (by simpa only [one_mul] using s.si)
    (by simpa only [ite_mul,one_mul,neg_one_mul] using s.sj) no s.order s.approx s.start_neg
    endSign s.turn s.first out

end FiveSample

namespace ScaleArray
variable {A : ScaleArray K L} {m : ℕ}

theorem Ready.opposite (ready : A.Ready m) (n : ℕ) (E : PlaneEquation A.P) (a : ℝ) (ha : a ≠ 0) :
    ∃ rev p i j, FiveSample K A.I A.J E rev p i j (if rev then -a else a)
      (if rev then a else -a) := by
  obtain ⟨c⟩ := A.cluster m n E a ha
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨rev,_,pen⟩ := c.pentagon pic
  exact ⟨rev,_,_,_,c.sample rev ht o pen⟩

theorem Ready.axis (ready : A.Ready m) (n : ℕ) (E : PlaneEquation A.P) :
    ∃ rev p i j, FiveSample K A.I A.J E rev p i j 1 (if i = 0 then 1 else -1) := by
  obtain ⟨rev,i,j,c,ei,ej,order⟩ := A.axis_cluster m n E
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨color,ho,pen⟩ := c.pentagon pic
  have e : rev = color := by
    by_contra ne
    have less := c.station_order_iff.mp order
    have less' := c.station_order_iff.mp ho
    cases rev <;> cases color <;> first | exact ne rfl | exact lt_asymm less less'
  subst color
  have S := c.sample rev ht o pen
  refine ⟨rev,fiveTimes c.t rev,firstLabel rev c.i c.j,lastLabel rev c.i c.j,?_⟩
  have f : (if rev then (if ¬ rev ∧ i ≠ 0 then (-1:ℝ) else 1)
           else (if rev ∧ j ≠ 5 then -1 else 1)) = 1 := by cases rev <;> simp
  have g : (if rev then (if rev ∧ j ≠ 5 then (-1:ℝ) else 1)
           else (if ¬ rev ∧ i ≠ 0 then -1 else 1)) = (if firstLabel rev c.i c.j = 0 then 1 else -1) := by
    rw [ei,ej]
    have mir : ∀ k, mirrorLabel k = 0 ↔ k = 5 := by decide
    cases rev <;> simp [firstLabel,mir,ite_not]
  rwa [f,g] at S

end ScaleArray
end
end Tame.Ray.Box
