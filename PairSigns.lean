module

public import JointData

@[expose] public section

/-!
# Signs forced by opposite displacements

The determinant of the two unsigned columns is positive in model order.
Cramer's rule expresses each sign test as a positive column sum times
the square of the displacement, divided by this determinant.
-/
namespace Tame.Ray.Box.ConeTest
open Displacement

theorem pair_signs {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {i j : Fin 6} (lt : i < j) {a x y : ℝ} (ha : a ≠ 0)
    (eq : pairMix (Model.orient i • f i) (Model.orient j • f j) x y = (a,-a)) :
    0 < (a * Model.orient i) * x ∧ 0 < (-a * Model.orient j) * y := by
  have pos : 0 < det (f i) (f j) := sub_pos.mpr (sec.det i j lt)
  have e : pairMix (f i) (f j) (Model.orient i * x) (Model.orient j * y) = (a,-a) := by
    rw [← eq]
    apply Prod.ext <;> simp [pairMix] <;> ring
  obtain ⟨hx,hy⟩ := cramer_unique pos.ne' e
  have left : a * det (a,-a) (f j) = a^2 * ((f j).1 + (f j).2) := by
    simp only [det]
    ring
  have right : -a * det (f i) (a,-a) = a^2 * ((f i).1 + (f i).2) := by
    simp only [det]
    ring
  constructor
  · rw [mul_assoc, ← hx, ← mul_div_assoc, left]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (sec.first j).2.2) pos
  · rw [mul_assoc, ← hy, ← mul_div_assoc, right]
    exact div_pos (mul_pos (sq_pos_of_ne_zero ha) (sec.first i).2.2) pos

end Tame.Ray.Box.ConeTest
