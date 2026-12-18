module

public import Tame.Statement

@[expose] public section

/-!
# Coordinates for lifting a planar arc

Subtracting the two in-plane components of a vector of unit height
gives a lift preserving both station and transverse coordinate.
-/
namespace Tame.Arc

theorem axes {H X F : Space →ₗ[ℝ] ℝ} {v t : Space}
    (nh : H ≠ 0) (hv : H v = 0) (ht : H t = 0)
    (xv : X v = 0) (xt : 0 < X t) (fv : F v = 1) :
    ∃ n : Space, H n = 1 ∧ X n = 0 ∧ F n = 0 ∧
      (∀ x y : Space, F x = F y → X x = X y → H x = H y → x = y) := by
  obtain ⟨p, hp⟩ : ∃ p : Space, H p ≠ 0 := by
    by_contra! h
    exact nh (by ext p; exact h p)
  let z := (H p)⁻¹ • p
  have hz : H z = 1 := by simp only [z,map_smul,smul_eq_mul,inv_mul_cancel₀ hp]
  let w := z - (X z / X t) • t
  have hw : H w = 1 := by simp [w,hz,ht]
  have xw : X w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ xt.ne',sub_self]
  let n := w - F w • v
  have hn : H n = 1 := by simp [n,hw,hv]
  have xn : X n = 0 := by simp [n,xw,xv]
  have fn : F n = 0 := by simp [n,fv]
  refine ⟨n,hn,xn,fn,?_⟩
  let T : Space →ₗ[ℝ] Space :=
    (EuclideanSpace.projₗ 0).smulRight v +
      ((EuclideanSpace.projₗ 1).smulRight t + (EuclideanSpace.projₗ 2).smulRight n)
  have ev (q : Space) : T q = q 0 • v + (q 1 • t + q 2 • n) := rfl
  have ker (q : Space) (f : F (T q) = 0) (x : X (T q) = 0) (h : H (T q) = 0) :
      q = 0 := by
    have c : q 2 = 0 := by simpa [ev,hv,ht,hn] using h
    have b : q 1 = 0 := by simpa [ev,xv,xn,xt.ne'] using x
    have a : q 0 = 0 := by simpa [ev,b,fv,fn] using f
    ext i
    fin_cases i
    · exact a
    · exact b
    · exact c
  have onto : Function.Surjective T := by
    apply LinearMap.surjective_of_injective
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    apply ker <;> rw [hq,map_zero]
  intro x y f a h
  obtain ⟨q,hq⟩ := onto (x-y)
  have zero := ker q (by rw [hq,map_sub,f,sub_self])
    (by rw [hq,map_sub,a,sub_self]) (by rw [hq,map_sub,h,sub_self])
  exact sub_eq_zero.mp (by rw [← hq,zero,map_zero])

end Tame.Arc
