module

public import SignedSamples
public import ArmUnique

@[expose] public section

/-!
# Which departures survive on distinct intervals

Opposite constant requests rule out different signs at the two ends of
the second section. A pair of positive, rapidly decreasing requests
rules out a common sign at the two ends of the first section.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

structure MixedEnds (E : PlaneEquation A.P) (rev : Bool) : Prop where
  distinct : A.I ≠ A.J
  initial : ArmEnd K (-E.H) (-E.d) A.I (!rev)
  initial_only : ¬ ArmEnd K E.H E.d A.I (!rev)
  other : ArmEnd K E.H E.d A.I rev
  other_only : ¬ ArmEnd K (-E.H) (-E.d) A.I rev
  final : ∀ r, ArmEnd K E.H E.d A.J r
  final_only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r
  near_I : ∀ t, K.curve t ∈ A.I →
    (∀ᶠ s in 𝓝 t, E.H (K.curve s) ≤ E.d) ∨ (∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s))
  near_J : ∀ t, K.curve t ∈ A.J → ∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s)

namespace ScaleArray
variable (no : ¬ HasTrefoilHexagon K) (ne : A.I ≠ A.J)
include no ne

theorem final_consistent (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.J false ∧ ArmEnd K (-E.H) (-E.d) A.J true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨rev,p,i,j,s⟩ := hm.opposite 0 E 1 one_ne_zero
  have out := A.pin.left.outside A.pin.right ne s.first
  cases rev
  · exact s.block_end no out f
  · have t : FiveSample K A.I A.J E.flip true p i j 1 (-1) := by
      simpa only [if_true,neg_neg] using s.flip
    exact t.block_end no out r

theorem initial_incompatible (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.I false ∧ ArmEnd K E.H E.d A.I true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨rev,p,i,j,s⟩ := hm.axis 0 E
  apply s.block_start no (A.pin.right.outside A.pin.left ne.symm s.last)
  cases rev
  · exact r
  · exact f

theorem orient_final :
    ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.J r) ∧
      ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r := by
  have hp := listed_closed A.pin.listed
  obtain ⟨G⟩ := plane_equation ⟨A.P,A.pin.listed⟩
  let E : PlaneEquation A.P := G
  have choose : ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.J false := by
    rcases arm_end_choice hp E A.pin.right false with h|h
    · exact ⟨E,h⟩
    exact ⟨E.flip,h⟩
  obtain ⟨F,hf⟩ := choose
  have nt : ¬ ArmEnd K (-F.H) (-F.d) A.J true :=
    fun h => A.final_consistent no ne F ⟨hf,h⟩
  have ht := (arm_end_choice hp F A.pin.right true).resolve_right nt
  have nf : ¬ ArmEnd K (-F.H) (-F.d) A.J false := by
    intro h
    apply A.final_consistent no ne F.flip
    refine ⟨h,?_⟩
    simpa only [PlaneEquation.flip,neg_neg] using ht
  exact ⟨F,fun r => by cases r <;> assumption,fun r => by cases r <;> assumption⟩

theorem mixed_ends : ∃ (E : PlaneEquation A.P) (rev : Bool), MixedEnds A E rev := by
  obtain ⟨E,yes,only⟩ := A.orient_final no ne
  have hp := listed_closed A.pin.listed
  obtain ⟨h,one⟩ := arm_end_both_sides hp E A.pin.left
    (A.initial_incompatible no ne E) (A.initial_incompatible no ne E.flip)
  have upper := arm_end_nonneg hp E A.pin.right (only false) (only true)
  rcases h with ⟨f,r,nf,nr⟩|⟨f,r,nf,nr⟩
  · exact ⟨E,false,ne,r,nr,f,nf,yes,only,one,upper⟩
  exact ⟨E,true,ne,f,nf,r,nr,yes,only,one,upper⟩

end ScaleArray
end
end Tame.Ray.Box
