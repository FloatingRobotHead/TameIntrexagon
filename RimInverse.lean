module

public import WeakSakuma

/-!
# Inverse parameters along the square

There are four affine formulas for the parameter of a point on the rim.
At a corner the formulas need only agree modulo one.
-/
@[expose] public section
namespace WeakSakuma
open Set Metric

theorem rim_inverse_pieces :
    ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
      ∀ x : ℝ × ℝ, ‖x‖ = 1 → ∃ i,
        let t := c i + a i * x.1 + b i * x.2
        0 ≤ t ∧ t ≤ 1 ∧ rim (modOne t) = x := by
  let c : Bool × Bool → ℝ := fun p =>
    if p.1 then (if p.2 then 7/8 else 5/8) else (if p.2 then 3/8 else 1/8)
  let a : Bool × Bool → ℝ := fun p => if p.2 then 0 else (if p.1 then 1/8 else -1/8)
  let b : Bool × Bool → ℝ := fun p => if p.2 then (if p.1 then 1/8 else -1/8) else 0
  refine ⟨Bool × Bool,inferInstance,c,a,b,?_⟩
  intro x hx
  have mem : x ∈ sphere (0 : ℝ × ℝ) 1 := by rw [mem_sphere,dist_zero_right,hx]
  obtain ⟨t,ht,eq⟩ := squareParam_surj ⟨x,mem⟩
  change squareParam t = x at eq
  obtain ⟨i,hi⟩ : ∃ i, c i + a i * x.1 + b i * x.2 = t := by
    rw [← eq]
    unfold squareParam
    split_ifs
    · exact ⟨(false,false),by simp [a,b,c]; ring⟩
    · exact ⟨(false,true),by simp [a,b,c]; ring⟩
    · exact ⟨(true,false),by simp [a,b,c]; ring⟩
    exact ⟨(true,true),by simp [a,b,c]; ring⟩
  refine ⟨i,?_⟩
  dsimp only
  rw [hi]
  exact ⟨ht.1,ht.2,(square_apply ht).trans eq⟩

end WeakSakuma
end
