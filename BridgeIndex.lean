module

public import BridgeBound
public import SixPoints
public import Mathlib.Data.Set.Card

@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

/-- Number of local maxima of a height in one period, allowing infinitely many. -/
def heightMultiplicity (K : Knot) (H : Form) : ℕ∞ :=
  {t | t ∈ Ico (0:ℝ) 1 ∧ IsLocalMax (H ∘ K.curve) t}.encard

private lemma maximum_fract {g : ℝ → ℝ} (per : Function.Periodic g 1) {x : ℝ}
    (mx : IsLocalMax g x) : IsLocalMax g (Int.fract x) := by
  have eq (y : ℝ) : g (y + (⌊x⌋ : ℝ)) = g y := by
    simpa only [mul_one] using (per.int_mul ⌊x⌋) y
  have atPoint : IsLocalMax g (Int.fract x + (⌊x⌋ : ℝ)) := by rwa [Int.fract_add_floor]
  have comp := atPoint.comp_continuous (g:=fun y : ℝ => y+(⌊x⌋:ℝ)) (by fun_prop)
  simpa only [Function.comp_def,eq] using comp

theorem height_multiplicity_ge_two (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (range K.curve)) (H : Form) (nz : H≠0) :
    2 ≤ heightMultiplicity K H := by
  obtain ⟨p,q,pq,qp,mp,mq⟩ := two_height_maxima_every_direction K ta kn H nz
  have per : Function.Periodic (H ∘ K.curve) 1 := fun x => congrArg H (K.periodic x)
  have ne : Int.fract p ≠ Int.fract q := by
    intro e
    exact Ray.knot_distinct K pq qp (by rw [←Ray.knot_fract K p,←Ray.knot_fract K q,e])
  apply (le_encard_iff_exists_fin_injective _ 2).mpr
  refine ⟨![Int.fract p,Int.fract q],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨⟨Int.fract_nonneg p,Int.fract_lt_one p⟩,maximum_fract per mp⟩
    · exact ⟨⟨Int.fract_nonneg q,Int.fract_lt_one q⟩,maximum_fract per mq⟩
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

/-- Bridge index as the infimum of height multiplicities over tame
representatives in an ambient-isotopy class and nonzero linear heights. -/
def bridgeIndex (K : Knot) : ℕ∞ :=
  ⨅ (J : Knot) (_ : IsTame J) (_ : AmbientIsotopic (range J.curve) (range K.curve))
    (H : Form) (_ : H≠0), heightMultiplicity J H

theorem bridge_index_ge_two (K : Knot) (kn : ¬ IsUnknot (range K.curve)) :
    2 ≤ bridgeIndex K := by
  apply le_iInf
  intro J
  apply le_iInf
  intro tame
  apply le_iInf
  intro iso
  apply le_iInf
  intro H
  apply le_iInf
  intro nz
  apply height_multiplicity_ge_two J tame _ H nz
  intro unknot
  exact kn (iso.symm.trans unknot)
end
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.bridge_index_ge_two
