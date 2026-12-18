module

public import ConeReduction

@[expose] public section

/-!
# Final signs of an arm

For traversal from a point outside a planar section to a point of that
section, an available incoming sign recurs in every final approach to
the section. An intermediate contact with the opposite departure either leaves room for such a
marker, or is approached by that sign itself. In the latter case any
opposite sign must approach it from the side away from the final point.
-/
namespace Tame.Ray.Box
open Set Filter Topology

def ArmEnd (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (J : Set Space) (rev : Bool) : Prop :=
  ∀ x q y : ℝ, (if rev then y < q ∧ q < x ∧ x < y+1 else x < q ∧ q < y ∧ y < x+1) →
    K.curve x ∉ J → K.curve y ∈ J →
    (∃ m ∈ uIoo x y, d < H (K.curve m)) ∧
    ((∃ᶠ m in 𝓝 q, H (K.curve m) < d) →
      (∃ m ∈ uIoo q y, d < H (K.curve m)) ∨
      ((∃ᶠ m in 𝓝 q, d < H (K.curve m)) ∧
        (∃ᶠ m in 𝓝 q, q ∈ uIoo y m ∧ H (K.curve m) < d)))

theorem SectionInterval.outside {K : Knot} {P I J : Set Space}
    (hi : SectionInterval K P I) (hj : SectionInterval K P J) (ne : I ≠ J)
    {X : Space} (hx : X ∈ I) : X ∉ J := by
  intro hy
  obtain ⟨_,_,_,ei,_⟩ := hi
  obtain ⟨_,_,_,ej,_⟩ := hj
  rw [ei] at hx
  rw [ej] at hy
  exact ne (ei.trans ((connectedComponentIn_eq hx).trans
    ((connectedComponentIn_eq hy).symm.trans ej.symm)))

end Tame.Ray.Box
