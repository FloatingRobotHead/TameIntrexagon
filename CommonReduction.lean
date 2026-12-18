module

public import JDistinct
public import FullArcLimit
public import RoundTransferReduction

@[expose] public section

/-!
# Reduction to a single component of one planar section

The countable list for the collinear alternative is absorbed when choosing
the array. Thus the main statement has the original two knot hypotheses.
No separate condition on planar subarcs or on the number of contacts is used.
-/
namespace Tame
open Set Filter Topology Ray Ray.Box
namespace Ray.Box.Common
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

def OpposingCase (A : ScaleArray K L) : Prop :=
  ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true ∧
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Obstruction A F m n k

def FarCase (A : ScaleArray K L) (E : PlaneEquation A.P) : Prop :=
  (∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) ∧
    ∃ a b, FullArc K A.P A.I E a b ∧ FarRows A E a b ∧
    ∃ rev m k z x q y, Track A E a b rev m k z x q y

structure Shared (A : ScaleArray K L) : Prop where
  swept : Swept A
  same : A.I = A.J
  complex : ¬ TwoPieces K A.I
  line : ¬ NoThreeOnLines A.I
  cases : ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.I r) ∧
    (OpposingCase A ∨ FarCase A E)

theorem shared (h : Swept A) (no : ¬ HasTrefoilHexagon K)
    (inc : FlatLimit.exclusions K ⊆ L) : Shared A := by
  have same := h.same no inc
  obtain ⟨E,both,alt⟩ := conclusion same
  refine ⟨h,same,h.previous.shared same,h.common same,E,both,?_⟩
  rcases alt with ⟨F,_,left,right,tests⟩|⟨only,tests⟩
  · exact Or.inl ⟨F,left,right,tests⟩
  obtain ⟨a,b,full⟩ := canonical A E only
  have rows := far_rows same no full tests
  obtain ⟨m,k,rev,z,x,q,y,mono,stage,clock,lifts,blue⟩ := rows.sequence no full.lt
  exact Or.inr ⟨only,a,b,full,rows,rev,m,k,z,x,q,y,mono,stage,clock,lifts,blue⟩

end Ray.Box.Common

variable {K : Knot}

/-- The extra list is chosen by the proof. Any further countable
collection of lines can still be excluded in the initial selection. -/
def CommonObstruction (K : Knot) : Prop :=
  UniformManyHits K ∧ ∀ L : Set (Set Space), L.Countable →
    ∃ A : ScaleArray K (FlatLimit.exclusions K ∪ L), Common.Shared A

theorem common_of_failure (hits : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    CommonObstruction K := by
  refine ⟨hits,?_⟩
  intro L count
  obtain ⟨A,h⟩ := swept_array hits no ((FlatLimit.countable_exclusions K).union count)
  exact ⟨A,Common.shared h no subset_union_left⟩

theorem homeomorphic_common (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve)) :
    HasTrefoilHexagon K ∨ CommonObstruction K :=
  or_iff_not_imp_left.mpr (common_of_failure (tame.uniform_many_hits WeakSakuma.winding_one_pl ne))

theorem common_alternatives (tame : IsTame K) (ne : ¬ IsUnknot (range K.curve)) :
    HasTrefoilHexagon K ∨ AperiodicTransfer K ∨ CommonObstruction K := by
  apply or_iff_not_imp_left.mpr
  intro no
  rcases tame_alternatives tame ne with done|ex|obs
  · exact (no done).elim
  · exact Or.inl ex.aperiodic
  exact Or.inr (common_of_failure obs.1.1.1 no)

theorem main_of_common_cases
    (transfer : ∀ K : Knot, IsTame K → AperiodicTransfer K → HasTrefoilHexagon K)
    (plane : ∀ K : Knot, IsTame K → ¬ IsUnknot (range K.curve) →
      CommonObstruction K → HasTrefoilHexagon K) : MainClaim := by
  intro K tame ne
  rcases common_alternatives tame ne with done|exc|obs
  · exact done
  · exact transfer K tame exc
  exact plane K tame ne obs

/-- A consequence concerning only individual components. Other
components and isolated contacts in their plane are unrestricted. -/
def ComponentTest (K : Knot) : Prop :=
  ∀ H, SpannedByArcs K H → ¬ OneSided K H → ∀ I, SectionInterval K H I →
    ∀ E : PlaneEquation H, (∀ r, ArmEnd K E.H E.d I r) →
      TwoPieces K I ∨ NoThreeOnLines I

theorem component_test (hits : UniformManyHits K) (test : ComponentTest K) :
    HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨A,h⟩ := (common_of_failure hits no).2 ∅ countable_empty
  obtain ⟨E,both,_⟩ := h.cases
  exact (test _ A.pin.span h.swept.previous.cutting _ A.pin.left E both).elim h.complex h.line

theorem isotopic_component_test (poly : PolygonalByIsotopy K)
    (ne : ¬ IsUnknot (range K.curve)) (test : ComponentTest K) : HasTrefoilHexagon K :=
  component_test (poly.uniform_hits ne) test

theorem regular_component_test (smooth : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve))
    (test : ComponentTest K) : HasTrefoilHexagon K :=
  component_test (regular_uniform_hits smooth nz ne) test

theorem homeomorphic_component_test (tame : IsTame K)
    (ne : ¬ HomeomorphicCircle (range K.curve)) (test : ComponentTest K) :
    HasTrefoilHexagon K :=
  component_test (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) test

end Tame
