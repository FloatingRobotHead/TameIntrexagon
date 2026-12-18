module

public import Tame.TriangleTest

@[expose] public section

/-!
# Lifting a marker with two prescribed fixed vertices

Start the lift by giving G height one, E and F height zero. The marker
equations then prescribe the heights of T and Q. Subtracting an affine
function of the station preserves both equations, and lets any two
distinct stations stay at height zero.
-/
namespace Tame.Triangle

theorem lift_marker (P : Fin 5 → Space)
    (mk : Marker (P 0) (P 1) (P 2) (P 3) (P 4))
    (L : Space →ₗ[ℝ] ℝ) (n : Space) {i j : Fin 5} (ne : L (P i) ≠ L (P j)) :
    ∃ (h : Fin 5 → ℝ) (c : ℝ), h i = 0 ∧ h j = 0 ∧
      h 2 - h 0 = c * L (P 2 - P 0) ∧
      h 3 - h 0 = 1 + c * L (P 3 - P 0) ∧
      Nonempty (Marker (P 0+h 0 • n) (P 1+h 1 • n) (P 2+h 2 • n)
        (P 3+h 3 • n) (P 4+h 4 • n)) := by
  let B : Fin 5 → ℝ := ![0, mk.t*mk.z + mk.l + mk.m*(mk.z/(mk.z+mk.w)), 0, 1, mk.z]
  let c := (B i - B j) / (L (P j) - L (P i))
  let h := fun k => B k - B i + c * (L (P k) - L (P i))
  have hi : h i = 0 := by simp [h]
  have hj : h j = 0 := by
    dsimp only [h, c]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
    ring
  have b₀ : B 0 = 0 := rfl
  have b₁ : B 1 = mk.t*mk.z + mk.l + mk.m*(mk.z/(mk.z+mk.w)) := rfl
  have b₂ : B 2 = 0 := rfl
  have b₃ : B 3 = 1 := rfl
  have b₄ : B 4 = mk.z := rfl
  refine ⟨h,c,hi,hj,?_,?_,?_⟩
  · dsimp only [h]
    rw [b₂,b₀,map_sub]
    ring
  · dsimp only [h]
    rw [b₃,b₀,map_sub]
    ring
  have tip := congrArg L mk.tip
  have inside := congrArg L mk.inside
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at tip inside
  have htip : h 4 = mk.z * h 3 + mk.w * h 2 - mk.a * h 0 := by
    dsimp only [h]
    rw [b₄,b₃,b₂,b₀]
    linear_combination c * tip + (B i + c * L (P i)) * mk.sumd
  have mix : mk.z/(mk.z+mk.w) + mk.w/(mk.z+mk.w) = 1 := by
    rw [← add_div,div_self (add_pos mk.hz mk.hw).ne']
  have hinside : h 1 = mk.t * h 4 + mk.l * h 3 +
      mk.m * ((mk.z/(mk.z+mk.w)) * h 3 + (mk.w/(mk.z+mk.w)) * h 2) := by
    dsimp only [h]
    rw [b₁,b₄,b₃,b₂]
    linear_combination c * inside + (B i + c * L (P i)) * mk.sumq +
      (B i + c * L (P i)) * mk.m * mix
  refine ⟨⟨mk.a,mk.z,mk.w,mk.t,mk.l,mk.m,mk.ha,mk.hz,mk.hw,mk.ht,mk.hl,mk.hm,
    mk.sumd,mk.sumq,?_,?_⟩⟩
  · conv_lhs => rw [mk.tip,htip]
    module
  · conv_lhs => rw [mk.inside,hinside]
    module

end Tame.Triangle
