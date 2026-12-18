module

public import LateMixed
public import PicEqTail

@[expose] public section

/-!
# Reading the original signed record on the mixed arm

The ordering of the station pair determines how to read the two
requested signs. Once read, the first selected index must be zero.
The conclusion retains the original station gap and the original
six-clock positions used to define the five projected times.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {a other u : ℝ} {rev : Bool}

namespace ScaleArray

def LateRecord (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (u : ℝ) (i j : Fin 6) (z : (A.test m n k).S) : Prop :=
  A.Signed E (if rev then 1 else u) (if rev then u else 1) i j z ∧
  A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) ∧ firstLabel rev i j = 0 ∧
  LateMixed A E rev u (fiveTimes (A.clock6 z ∘ fiveProjection i j) rev) (lastLabel rev i j)

def HasLate (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (u : ℝ) (m n k : ℕ) : Prop :=
  ∃ (z : (A.test m n k).S) (i j : Fin 6), A.LateRecord E rev u i j z

end ScaleArray

theorem MixedEnds.first_zero (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    {i j : Fin 6} {p : Fin 5 → ℝ} (ne : u ≠ 0)
    (s : FiveSample K A.I A.J E rev p i j u (if i = 0 then 1 else -u)) :
    i = 0 := by
  have out := A.pin.left.outside A.pin.right mix.distinct s.first
  have away := A.pin.right.outside A.pin.left mix.distinct.symm s.last
  have pos := (mix.final rev _ _ _ s.turn out s.last).1
  have back : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
    cases rev <;> exact s.turn
  obtain ⟨x,hx,neg⟩ := (mix.initial _ _ _ back away s.first).1
  rw [uIoo_comm] at hx
  exact (sign_mixed ne s.lt s.front s.rear s.si
    (by simpa only [ite_mul,one_mul] using s.sj) no s.order s.approx pos
    ⟨x,hx,neg_lt_neg_iff.mp neg⟩).1

theorem ScaleArray.Cluster.late_record (c : A.Cluster m n E a other)
    (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (ht : c.lateTrim) (o : c.ordered) (st : c.StationOrder rev)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) (ne : u ≠ 0)
    (first : (if rev then other else a) = u)
    (last : (if rev then a else other) = (if firstLabel rev c.i c.j = 0 then 1 else -u)) :
    ∀ᶠ k in atTop, A.LateRecord E rev u c.i c.j (c.z (c.φ k)) := by
  have s := c.sample rev ht o pen
  rw [first,last] at s
  have zero := mix.first_zero no ne s
  rw [if_pos zero] at last
  have ea : (if rev then (1:ℝ) else u) = a := by
    cases rev
    · exact first.symm
    · exact last.symm
  have eb : (if rev then u else (1:ℝ)) = other := by
    cases rev
    · exact last.symm
    · exact first.symm
  have mixed := c.late_mixed mix no ht o pen zero last (first ▸ ne)
  rw [first] at mixed
  filter_upwards [c.station_gap_late st,mixed] with k gap recd
  exact ⟨by rw [ea,eb]; exact c.signed k,gap,zero,recd⟩

end
end Tame.Ray.Box
