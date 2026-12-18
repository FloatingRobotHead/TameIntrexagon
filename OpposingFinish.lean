module

public import CommonReduction
public import FullArcFinish
public import ExitOscillation

@[expose] public section

/-! A section that survives the sweep must admit opposite end
signs and have both signs accumulating at a single endpoint.
This conclusion is used internally, never assumed of the knot. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem FarCase.trefoil {E : PlaneEquation A.P} (h : FarCase A E)
    (same : A.I = A.J) : HasTrefoilHexagon K := by
  obtain ⟨only,a,b,full,_,rev,m,k,z,x,q,y,t⟩ := h
  exact t.trefoil same full only

theorem opposing_of_failure (same : A.I = A.J) (no : ¬ HasTrefoilHexagon K) :
    ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true ∧
      (∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Obstruction A F m n k) ∧
      ∃ E : PlaneEquation A.P, Oscillation K A.P A.I E := by
  obtain ⟨E,both,alt⟩ := conclusion same
  rcases alt with ⟨F,eq,left,right,tests⟩|⟨only,tests⟩
  · refine ⟨F,left,right,tests,E,oscillation A E both ?_⟩
    rcases eq with rfl|rfl
    · exact ⟨true,right⟩
    exact ⟨false,left⟩
  obtain ⟨a,b,full⟩ := canonical A E only
  have rows := far_rows same no full tests
  obtain ⟨m,k,rev,z,x,q,y,mono,stage,clock,lifts,blue⟩ := rows.sequence no full.lt
  have far : FarCase A E :=
    ⟨only,a,b,full,rows,rev,m,k,z,x,q,y,mono,stage,clock,lifts,blue⟩
  exact (no (far.trefoil same)).elim

end Tame.Ray.Box.Common
