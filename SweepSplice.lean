module

public import SweepRawPair
public import SweepSpliceDef
public import SweepSeam

@[expose] public section

/-!
# A pinned scale array closed under interchanging hits

The construction retains the error tolerance and a station separation
for any two counted hits. The two representatives at the seam have the
same rays. Consequently every combination of the recorded colors at one
base is a record, with exactly its original signs on the curve.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

namespace ConeTest
variable (D : ConeTest K)

theorem side_of_curve {P : Set Space} (E : PlaneEquation P) {i j : Fin 6} {z w : D.S}
    (eq : K.curve (D.time z.val i) = K.curve (D.time w.val j)) (s : ℝ) :
    D.side E.H E.d z.val i s ↔ D.side E.H E.d w.val j s :=
  splice_sign eq (fun v => s * (E.H v - E.d))

private theorem frame_curve {z w : D.S} (eq : D.base z = D.base w)
    (i : Fin 6) (h₀ : i ≠ 0) (h₅ : i ≠ 5) :
    K.curve (D.time z.val i) = K.curve (D.time w.val i) := by
  have e : vertices K D.w z.val.1 = vertices K D.w w.val.1 := congrArg Subtype.val eq
  fin_cases i
  · exact False.elim (h₀ rfl)
  · exact congrFun e 1
  · exact congrFun e 3
  · exact congrFun e 2
  · exact congrFun e 0
  exact False.elim (h₅ rfl)

private theorem splice_time_first (z : TestPoint D.τ) :
    D.time z 0 = z.1.1.1.val + z.2.1.val := rfl

private theorem splice_time_last (z : TestPoint D.τ) :
    D.time z 5 = z.1.1.1.val + z.2.2.1.val := rfl

private theorem choose_pair
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    (spacing : CrossSpacing K D.ρ D.τ D.σ D.η)
    (z w : D.S) (eq : D.base z = D.base w) :
    ∃ q : D.S, D.base q = D.base z ∧
      D.value false q.val = D.value false z.val ∧ D.value true q.val = D.value true w.val ∧
      K.curve (D.time q.val 0) = K.curve (D.time z.val 0) ∧
      K.curve (D.time q.val 5) = K.curve (D.time w.val 5) := by
  have e : vertices K D.w z.val.1 = vertices K D.w w.val.1 := congrArg Subtype.val eq
  have h₁ : first K z.val.1.1 = first K w.val.1.1 := congrFun e 0
  have h₂ : second K z.val.1.1 = second K w.val.1.1 := congrFun e 2
  have valid : splicePair z.val w.val ∈ D.S := raw_splice (z := z.val) (v := w.val)
    (hw := D.hw) (hs := D.hs) (c := D.c) (p := D.p) (μ := D.μ) (κ := D.κ)
    (E := D.E) (C := D.C) (level := D.level) D.ht D.he spacing z.property w.property
    h₁ h₂ (D.rayAt_vertices true seam e)
  refine ⟨⟨splicePair z.val w.val,valid⟩,Subtype.ext rfl,rfl,rfl,?_,?_⟩
  · rw [D.splice_time_first,D.splice_time_first]
    rfl
  rw [D.splice_time_last,D.splice_time_last]
  exact splice_shift (K := K) (x := z.val.1.1.1.val) (y := w.val.1.1.1.val) h₁ w.val.2.2.1.val

end ConeTest
namespace ScaleArray
open ConeTest

theorem spliced_of_spacing {A : ScaleArray K L} (seam : A.Seamed)
    (spacing : ∀ m n k, let D := A.test m n k
                        CrossSpacing K D.ρ D.τ D.σ D.η) : A.Spliced := by
  intro m n k E rev z w eq
  let D := A.test m n k
  cases rev
  · obtain ⟨q,hq,f,t,h₀,h₅⟩ := D.choose_pair (seam m n k) (spacing m n k) w z eq.symm
    have base := hq.trans eq.symm
    refine ⟨q,base,t,f,h₅,h₀,?_,D.side_of_curve E h₀⟩
    intro i hi
    by_cases top : i = 5
    · subst i
      exact D.side_of_curve E h₅
    exact D.side_of_curve E (D.frame_curve base i hi top)
  obtain ⟨q,hq,f,t,h₀,h₅⟩ := D.choose_pair (seam m n k) (spacing m n k) z w eq
  refine ⟨q,hq,f,t,h₀,h₅,?_,D.side_of_curve E h₅⟩
  intro i hi
  by_cases bot : i = 0
  · subst i
    exact D.side_of_curve E h₀
  exact D.side_of_curve E (D.frame_curve hq i bot hi)

theorem spliced_reciprocal (h : ManyHits K (Option Bool)) (no : ¬ HasTrefoilHexagon K)
    {L : Set (Set Space)} (cl : L.Countable) :
    ∃ A : ScaleArray K L, A.Seamed ∧ A.Spliced ∧ A.RaySmall ∧ A.Reciprocal := by
  obtain ⟨A,seam,ratios,space⟩ := with_spacing h no cl
  exact ⟨A,seam,spliced_of_spacing seam (fun m n k => (space m n k).1),
    fun m n k => (space m n k).2,ratios⟩

theorem spliced (h : ManyHits K (Option Bool)) (no : ¬ HasTrefoilHexagon K)
    {L : Set (Set Space)} (cl : L.Countable) :
    ∃ A : ScaleArray K L, A.Seamed ∧ A.Spliced ∧ A.RaySmall := by
  obtain ⟨A,seam,splice,small,_⟩ := spliced_reciprocal h no cl
  exact ⟨A,seam,splice,small⟩

end ScaleArray
end
end Tame.Ray.Box
