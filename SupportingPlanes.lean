module

public import Intrexagon
public import FinalSigns

@[expose] public section

/-!
# Supporting planes do not carry the obstruction

The common-section argument needs only one-sidedness when the two
distinguished intervals coincide. For distinct intervals the two
initial departures cannot have the same sign. Together these remove
any restriction on the number of arcs in a supporting plane.
-/
namespace Tame
open Set Ray Ray.Box Filter Topology

variable {K : Knot}
namespace Ray.Box.ScaleArray
variable {L : Set (Set Space)} (A : ScaleArray K L)

theorem not_supporting (h : UniformManyHits K) (no : ¬ HasTrefoilHexagon K) :
    ¬ OneSided K A.P := by
  intro side
  have ne := A.separate_sections h side
  obtain ⟨E,a,ha,bound⟩ := side
  have orient : ∃ F : PlaneEquation A.P, ∀ t, F.d ≤ F.H (K.curve t) := by
    rcases ha.lt_or_gt with neg|pos
    · refine ⟨E.flip,fun t => neg_le_neg (sub_nonpos.mp ?_)⟩
      exact le_of_not_gt fun hi => (mul_neg_of_neg_of_pos neg hi).not_ge (bound t)
    exact ⟨E,fun t => sub_nonneg.mp (nonneg_of_mul_nonneg_right (bound t) pos)⟩
  obtain ⟨F,up⟩ := orient
  obtain ⟨m,ready⟩ := A.ready.exists
  obtain ⟨v,p,i,j,s⟩ := ready.axis 0 F
  have away := A.pin.right.outside A.pin.left ne.symm s.last
  have mark := (arm_end_choice (listed_closed A.pin.listed) F A.pin.left (!v)).resolve_left
    (s.block_start no away)
  have back : if !v then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0+1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2+1 := by
    cases v <;> exact s.turn
  obtain ⟨t,_,down⟩ := (mark _ _ _ back away s.first).1
  exact (neg_lt_neg_iff.mp down).not_ge (up t)

end Ray.Box.ScaleArray

/-- Only planes which have curve points on both sides need to be tested. -/
def CuttingSections (K : Knot) : Prop :=
  ∀ P, SpannedByArcs K P → ¬ OneSided K P →
    IsPreconnected (range K.curve ∩ P) ∨ ThreeOnLines K P ∨ TwoPieceSection K P

theorem cutting_sections (hits : UniformManyHits K) (good : CuttingSections K) :
    HasTrefoilHexagon K := by
  by_contra no
  obtain ⟨A,_,_,⟨span,_,_,quad,disc,_⟩⟩ :=
    (combined_of_failure hits no).2.2 ∅ countable_empty
  rcases good _ span (A.not_supporting hits no) with conn|few|pieces
  · exact disc conn
  · exact quad.four few
  exact A.not_two_pieces hits pieces

theorem regular_cutting_sections (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve))
    (good : CuttingSections K) : HasTrefoilHexagon K :=
  cutting_sections (regular_uniform_hits h nz ne) good

theorem regular_supporting_planes (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) (ne : ¬ IsUnknot (range K.curve))
    (support : ∀ P, SpannedByArcs K P → OneSided K P) : HasTrefoilHexagon K :=
  regular_cutting_sections h nz ne fun P sp cut => (cut (support P sp)).elim

theorem tame_cutting_sections (tame : IsTame K) (ne : ¬ HomeomorphicCircle (range K.curve))
    (good : CuttingSections K) : HasTrefoilHexagon K :=
  cutting_sections (tame.uniform_many_hits WeakSakuma.winding_one_pl ne) good

end Tame
