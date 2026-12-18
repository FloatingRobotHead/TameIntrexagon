module

public import SweepPentasecant
public import SweepCommon

@[expose] public section

/-!
# Consequences for collinear points in plane sections

A component shared by the two ends of the initial chord must have
three collinear points. Separate components lead instead to a line
with five distinct contacts and a specific cyclic order.
-/
namespace Tame.Ray.Box
open Set
noncomputable section
variable {K : Knot} {H I J : Set Space} {b : Bool} {P : Space}

/-- Every line has at most four points of S, in affine coordinates
which put the first two ordered points at zero and one. -/
def FourOnLines (S : Set Space) : Prop :=
  ∀ A ∈ S, ∀ W ∈ S, A ≠ W → ∀ a v g : ℝ, 1 < a → a < v → v < g →
    A + a • (W-A) ∈ S → A + v • (W-A) ∈ S → A + g • (W-A) ∈ S → False

theorem PinnedPentasecant.five (h : PinnedPentasecant K H I J b P) :
    ¬ FourOnLines (range K.curve ∩ H) := by
  obtain ⟨A,W,a,v,g,_,_,nz,ha,hv,hg,rfl,AH,WH,PH,VH,GH,_,t,_,_,e⟩ := h
  intro four
  have ne : A ≠ W := (sub_ne_zero.mp nz).symm
  apply four A ⟨?_,AH⟩ W ⟨?_,WH⟩ ne a v g ha hv hg ⟨?_,PH⟩ ⟨?_,VH⟩ ⟨?_,GH⟩
  all_goals
    have inside (i) := show FiveTurns.listing b A W (A+a • (W-A)) (A+v • (W-A))
      (A+g • (W-A)) i ∈ range K.curve from ⟨t i,e i⟩
    cases b <;> first | exact inside 0 | exact inside 1 | exact inside 2 | exact inside 3 | exact inside 4

/-- The nondegenerate components each have no three
collinear points. The second condition concerns the entire section. -/
def SparseSection (K : Knot) (H : Set Space) : Prop :=
  (∀ I, SectionInterval K H I → NoThreeOnLines I) ∧ FourOnLines (range K.curve ∩ H)

end
end Tame.Ray.Box
