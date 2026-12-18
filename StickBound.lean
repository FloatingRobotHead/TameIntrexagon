module

public import SixGeneric

@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct

/-- A polygonal representative of a nontrivial tame knot needs at least six edges. -/
theorem six_sticks (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve))
    {n : ℕ} [NeZero n] (v : Fin n → Space)
    (trace : range K.curve = range (polygonMap v)) : 6 ≤ n := by
  obtain ⟨H,s,p,nz,inj,hit,avoid⟩ := six_intersections_avoiding K ta kn (range v) (finite_range v)
  have each (i : Fin 6) : ∃ j : Fin n, ∃ t : EdgeTime, edge (v j) (v (j+1)) t = p i := by
    have mem := (trace ▸ (hit i).1)
    obtain ⟨⟨j,t⟩,e⟩ := mem
    exact ⟨j,t,e⟩
  choose j t eq using each
  have jin : Function.Injective j := by
    intro a b same
    apply inj
    have ha := (hit a).2
    have hb := (hit b).2
    rw [←eq a] at ha
    rw [←eq b,←same] at hb
    have h : H (v (j a+1)) ≠ H (v (j a)) := by
      intro e
      have q : H (v (j a))=s := by
        simp only [edge,map_add,map_smul,smul_eq_mul,e] at ha
        nlinarith only [ha]
      exact avoid (v (j a)) (mem_range_self _) q
    have times : (t a : ℝ)=(t b : ℝ) := by
      simp only [edge,map_add,map_smul,smul_eq_mul] at ha hb
      have prod : ((t a : ℝ)-(t b : ℝ))*(H (v (j a+1))-H (v (j a)))=0 := by
        nlinarith only [ha,hb]
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr h))
    rw [←eq a,←eq b,←same,times]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j jin
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.six_sticks
