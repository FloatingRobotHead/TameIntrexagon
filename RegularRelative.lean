module

public import Tame.KnotRay

@[expose] public section

/-! A relative displacement bound obtained by taking the closest period. -/
namespace Tame

theorem regular_relative {K : Knot} {P : ℝ → Space} (per : Function.Periodic P 1)
    {c L : ℝ} (chords : ∀ x y : ℝ, |x-y| ≤ 1/2 →
      c * |x-y| ≤ dist (K.curve x) (K.curve y)) (nl : 0 ≤ L)
    (h : ∀ x y : ℝ, dist (P x - K.curve x) (P y - K.curve y) ≤ L * c * |x-y|)
    (x y : ℝ) : dist (P x - K.curve x) (P y - K.curve y) ≤
      L * dist (K.curve x) (K.curve y) := by
  let n : ℤ := ⌊x-y+1/2⌋
  have near : |x - n - y| ≤ 1/2 := by
    have lo : (n : ℝ) ≤ x-y+1/2 := Int.floor_le _
    have hi : x-y+1/2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have cp : K.curve (x-n) = K.curve x := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := x) n
  have pp : P (x-n) = P x := by
    simpa only [mul_one] using per.sub_int_mul_eq (x := x) n
  have bound := mul_le_mul_of_nonneg_left (chords _ _ near) nl
  rw [← mul_assoc] at bound
  simpa only [cp,pp] using (h (x-n) y).trans bound

end Tame
