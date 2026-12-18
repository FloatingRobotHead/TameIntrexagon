module

public import PlaneCorollaries
public import Tame.KnotRay

@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct
/-- A single affine plane contains six pairwise distinct spatial points of the knot. -/
theorem six_distinct_coplanar_points (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (p : Fin 6 → Space), H ≠ 0 ∧ Function.Injective p ∧
      ∀ i, p i ∈ range K.curve ∧ H (p i) = s := by
  obtain ⟨H,s,t,x,nz,_,_,_,arc,cut⟩ := milnor_six_intersections K ta kn
  have order : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := (arc i.castSucc).2
    have l := (arc i.succ).1
    fin_cases i <;> exact lt_trans (by simpa using h) l
  have width : x 5 < x 0 + 1 := by
    have w : x 5 < t 0 + 1 := by simpa using (arc 5).2
    linarith [(arc 0).1]
  have pair {i j : Fin 6} (h : i < j) : K.curve (x i) ≠ K.curve (x j) := by
    apply Ray.knot_distinct K (order h)
    have l := order.monotone (Fin.zero_le i)
    have r := order.monotone (Fin.le_last j)
    change x j ≤ x 5 at r
    linarith
  refine ⟨H,s,K.curve ∘ x,nz,?_,fun i => ⟨⟨x i,rfl⟩,cut i⟩⟩
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (pair h e).elim
  · exact h
  · exact (pair h e.symm).elim

theorem second_hull_contacts (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
        Hull.Excursions (fun t => H (K.curve t) - H (edge P Q u)) ∨
        Hull.Excursions (fun t => H (edge P Q u) - H (K.curve t)) :=
  Hull.second_hull_contacts tame_intrexagon_complete ta kn
end Tame.ClassicalKnots
