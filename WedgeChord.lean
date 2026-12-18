module

public import SurroundMargin
public import TransverseChord
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A transverse chord in an arbitrarily small sector

At one small radius choose two nearby slopes, one of each sign. If both
points occur, the chord joining them works. At any missing point the
translated curve still surrounds zero and has no zero, so we may use the
direction theorem. Only two point tests are required.
-/
namespace Tame.Directions

theorem wedge_chord {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*x z + b*y z < 0)
    {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∃ r k : ℝ, 0 < r ∧ r < δ ∧ |k| < ε ∧ ∃ p q, y p - k*x p < 0 ∧
      0 < y q - k*x q ∧ (x p - r)*(y q - k*x q) = (x q - r)*(y p - k*x p) := by
  obtain ⟨η,hη,margin⟩ := surround_margin x y sur
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min d hη)
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min e zero_lt_one)
  have small : |r| < η := (abs_of_pos hr).trans_lt (lt_min_iff.mp hr').2
  have missing (k : ℝ) (hk : |k| < min ε 1)
      (miss : ¬ ∃ z, x z = r ∧ y z = k*r) :
      ∃ p q, y p - k*x p < 0 ∧ 0 < y q - k*x q ∧
        (x p - r)*(y q - k*x q) = (x q - r)*(y p - k*x p) := by
    have small' : |k*r| < η := by
      rw [abs_mul]
      exact lt_trans (mul_lt_of_lt_one_left (abs_pos.mpr hr.ne') (lt_min_iff.mp hk).2) small
    refine transverse_chord (fun z => x z - r) (fun z => y z - k*x z)
      (cx.sub continuous_const) (cy.sub (continuous_const.mul cx)) ?_ ?_
    · intro z hzero hzr
      have hx := sub_eq_zero.mp hzr
      exact miss ⟨z,hx,by rw [sub_eq_zero.mp hzero,hx]⟩
    · intro a b hab
      have ne : a - b*k ≠ 0 ∨ b ≠ 0 := by
        by_cases hb : b = 0
        · simpa [hb] using hab
        · exact Or.inr hb
      obtain ⟨z,hz⟩ := margin r (k*r) small small' _ _ ne
      refine ⟨z,?_⟩
      change a*(x z - r) + b*(y z - k*x z) < 0
      rw [show a*(x z - r) + b*(y z - k*x z) =
        (a - b*k)*(x z - r) + b*(y z - k*r) by ring]
      exact hz
  have hp : |l| < min ε 1 := (abs_of_pos hl).trans_lt hl'
  have hn : |-l| < min ε 1 := by rwa [abs_neg]
  have rd := (lt_min_iff.mp hr').1
  by_cases low : ∃ z, x z = r ∧ y z = -l*r
  · by_cases high : ∃ z, x z = r ∧ y z = l*r
    · obtain ⟨p,xp,yp⟩ := low
      obtain ⟨q,xq,yq⟩ := high
      refine ⟨r,0,hr,rd,by simpa using e,p,q,?_,?_,?_⟩
      · simpa [yp] using neg_lt_zero.mpr (mul_pos hl hr)
      · simpa [yq] using mul_pos hl hr
      · simp [xp,xq]
    · exact ⟨r,l,hr,rd,(lt_min_iff.mp hp).1,missing l hp high⟩
  · exact ⟨r,-l,hr,rd,(lt_min_iff.mp hn).1,missing (-l) hn low⟩

end Tame.Directions
