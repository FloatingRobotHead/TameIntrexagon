module

public import Tame.Embedded

@[expose] public section

/-!
# Rational reference hexagon

The incidence data agree with the hypotheses of three_piercings_trefoil
in the analytic Fixed_Return project, after a cyclic rotation. Recognition
is optional. The direct proof in Tame.Identified uses the matched torus sheets.
The embeddedness and all three transverse piercings are unconditional.
-/
namespace Tame.Lift
open Model Set
noncomputable section

def Pierces (P Q A B C : Space) : Prop :=
  (∃ u ∈ Ioo (0 : ℝ) 1, ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    edge P Q u = α • A + β • B + γ • C) ∧ LinearIndependent ℝ ![A-C,B-C,Q-P]

/-- Interface for a knot-type recognition theorem. -/
def Recognition : Prop :=
  ∀ A B C D E F : Space, Pierces A B C D E → Pierces C D E F A → Pierces E F A B C →
    TrefoilHexagon ![A,B,C,D,E,F]

def sample : Fin 6 → Space
  | 0 => !₂[0,0,1]
  | 1 => !₂[0,0,-1]
  | 2 => !₂[2,7/40,9/10]
  | 3 => !₂[1,-1/2,0]
  | 4 => !₂[1,1/2,0]
  | 5 => !₂[2,-7/40,-9/10]

theorem sample_model : sample =
    fun i => modelSpaceVertex (1/2) (V (1/10) (1/20) 2) (D (1/10) (1/20) 2) (cyclicIndex i) := by
  funext i
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [sample,modelSpaceVertex,toSpace,cyclicIndex,vertex,V,D,ξ]

theorem sample_embedded : Function.Injective (polygonMap sample) := by
  rw [sample_model]
  refine model_embedded (b := 2) (d := 2) (by norm_num) (by norm_num) ?_
  rw [changed_nominal _ _ _ _ _ (by norm_num) (by norm_num)]
  apply sectors <;> norm_num

private theorem third {α : Type} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

theorem piercing_UV : Pierces (sample 1) (sample 2) (sample 3) (sample 4) (sample 5) := by
  constructor
  · refine ⟨19/37,?_,29/74,43/74,1/37,?_,?_,?_,?_,?_⟩ <;> norm_num [Set.mem_Ioo]
    ext i; fin_cases i <;> norm_num [sample,edge]
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    rw [Fin.sum_univ_three] at h
    have x := congrArg (fun a : Space => a 0) h
    have y := congrArg (fun a : Space => a 1) h
    have z := congrArg (fun a : Space => a 2) h
    norm_num [third,sample] at x y z
    fin_cases i <;> simp <;> linarith only [x,y,z]

theorem piercing_WZ : Pierces (sample 3) (sample 4) (sample 5) (sample 0) (sample 1) := by
  constructor
  · refine ⟨33/80,?_,1/2,19/40,1/40,?_,?_,?_,?_,?_⟩ <;> norm_num [Set.mem_Ioo]
    ext i; fin_cases i <;> norm_num [sample,edge]
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    rw [Fin.sum_univ_three] at h
    have x := congrArg (fun a : Space => a 0) h
    have y := congrArg (fun a : Space => a 1) h
    have z := congrArg (fun a : Space => a 2) h
    norm_num [third,sample] at x y z
    fin_cases i <;> simp <;> linarith only [x,y,z]

theorem piercing_DA : Pierces (sample 5) (sample 0) (sample 1) (sample 2) (sample 3) := by
  constructor
  · refine ⟨43/90,?_,29/90,11/30,14/45,?_,?_,?_,?_,?_⟩ <;> norm_num [Set.mem_Ioo]
    ext i; fin_cases i <;> norm_num [sample,edge]
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    rw [Fin.sum_univ_three] at h
    have x := congrArg (fun a : Space => a 0) h
    have y := congrArg (fun a : Space => a 1) h
    have z := congrArg (fun a : Space => a 2) h
    norm_num [third,sample] at x y z
    fin_cases i <;> simp <;> linarith only [x,y,z]

theorem sample_of_recognition (recognize : Recognition) : TrefoilHexagon sample := by
  obtain ⟨_,m,iso⟩ := recognize _ _ _ _ _ _ piercing_UV piercing_WZ piercing_DA
  have rot : ![sample 1,sample 2,sample 3,sample 4,sample 5,sample 0] =
      fun i : Fin 6 => sample (i+1) := by funext i; fin_cases i <;> rfl
  rw [rot,polygon_range_rotate] at iso
  exact ⟨sample_embedded,m,iso⟩
end
end Tame.Lift
