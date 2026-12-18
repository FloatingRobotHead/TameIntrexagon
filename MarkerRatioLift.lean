module

public import MarkerRatio

@[expose] public section

/-! Versions of MarkerLift and MarkerAffine retaining the same strict
coefficient bound. In both proofs the six coefficients are unchanged. -/
namespace Tame.Triangle
theorem lift_narrow {B : ℝ} (P : Fin 5 → Space)
    (mk : Marker (P 0) (P 1) (P 2) (P 3) (P 4))
    (bound : mk.l * mk.w < B * mk.z) (L : Space →ₗ[ℝ] ℝ) (n : Space) {i j : Fin 5} (ne : L (P i) ≠ L (P j)) :
    ∃ (h : Fin 5 → ℝ) (c : ℝ), h i = 0 ∧ h j = 0 ∧
      h 2 - h 0 = c * L (P 2 - P 0) ∧
      h 3 - h 0 = 1 + c * L (P 3 - P 0) ∧
      Narrow (P 0+h 0 • n) (P 1+h 1 • n) (P 2+h 2 • n)
        (P 3+h 3 • n) (P 4+h 4 • n) B := by
  let heights : Fin 5 → ℝ := ![0, mk.t*mk.z + mk.l + mk.m*(mk.z/(mk.z+mk.w)), 0, 1, mk.z]
  let c := (heights i - heights j) / (L (P j) - L (P i))
  let h := fun k => heights k - heights i + c * (L (P k) - L (P i))
  have hi : h i = 0 := by simp [h]
  have hj : h j = 0 := by
    dsimp only [h, c]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
    ring
  have b₀ : heights 0 = 0 := rfl
  have b₁ : heights 1 = mk.t*mk.z + mk.l + mk.m*(mk.z/(mk.z+mk.w)) := rfl
  have b₂ : heights 2 = 0 := rfl
  have b₃ : heights 3 = 1 := rfl
  have b₄ : heights 4 = mk.z := rfl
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
    linear_combination c * tip + (heights i + c * L (P i)) * mk.sumd
  have mix : mk.z/(mk.z+mk.w) + mk.w/(mk.z+mk.w) = 1 := by
    rw [← add_div,div_self (add_pos mk.hz mk.hw).ne']
  have hinside : h 1 = mk.t * h 4 + mk.l * h 3 +
      mk.m * ((mk.z/(mk.z+mk.w)) * h 3 + (mk.w/(mk.z+mk.w)) * h 2) := by
    dsimp only [h]
    rw [b₁,b₄,b₃,b₂]
    linear_combination c * inside + (heights i + c * L (P i)) * mk.sumq +
      (heights i + c * L (P i)) * mk.m * mix
  refine ⟨⟨mk.a,mk.z,mk.w,mk.t,mk.l,mk.m,mk.ha,mk.hz,mk.hw,mk.ht,mk.hl,mk.hm,
    mk.sumd,mk.sumq,?_,?_⟩,bound⟩
  · conv_lhs => rw [mk.tip,htip]
    module
  · conv_lhs => rw [mk.inside,hinside]
    module

theorem Narrow.affine {B : ℝ} {E Q F G T : Space} (h : Narrow E Q F G T B)
    (A : Space →ᵃ[ℝ] Space) :
    Narrow (A E) (A Q) (A F) (A G) (A T) B := by
  obtain ⟨mk,bound⟩ := h
  have shift (x : Space) : A x = A.linear x + A 0 := by
    have eq : A.linear (x-0) = A x - A 0 := A.linearMap_vsub x 0
    rw [sub_zero] at eq
    exact (sub_eq_iff_eq_add.mp eq.symm)
  refine ⟨⟨mk.a,mk.z,mk.w,mk.t,mk.l,mk.m,mk.ha,mk.hz,mk.hw,mk.ht,mk.hl,mk.hm,
    mk.sumd,mk.sumq,?_,?_⟩,bound⟩
  · rw [shift T,shift G,shift F,shift E,congrArg A.linear mk.tip,map_sub,map_add,map_smul,map_smul,map_smul]
    calc
      _ = mk.z • A.linear G + mk.w • A.linear F - mk.a • A.linear E +
          (mk.z+mk.w-mk.a) • A 0 := by rw [mk.sumd,one_smul]
      _ = _ := by module
  · let z := mk.z/(mk.z+mk.w)
    let w := mk.w/(mk.z+mk.w)
    have zw : z+w = 1 := by
      dsimp only [z,w]
      rw [← add_div,div_self (add_pos mk.hz mk.hw).ne']
    have sum : mk.t+mk.l+mk.m*(z+w) = 1 := by rw [zw,mul_one,mk.sumq]
    rw [shift Q,shift T,shift G,shift F,congrArg A.linear mk.inside]
    simp only [map_add,map_smul]
    calc
      _ = mk.t • A.linear T + mk.l • A.linear G +
          mk.m • (z • A.linear G + w • A.linear F) +
          (mk.t+mk.l+mk.m*(z+w)) • A 0 := by rw [sum,one_smul]
      _ = _ := by dsimp only [z,w]; module

end Tame.Triangle
