module

public import Tame.Statement
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two frames of a crossing triangle

The opposite signs of G at w and z, with positive stations S, make
the corresponding two by two determinant positive. The third vertex
u lies off H = 0. The two facts give both a basis and separating forms.
-/

namespace Tame.Directions

/-- Only the signs at the three vertices enter the basis argument. -/
theorem triangle_frame_of_signs {S G H : Space →ₗ[ℝ] ℝ} {u w z : Space}
    (sw : 0 < S w) (sz : 0 < S z) (gw : G w < 0) (gz : 0 < G z)
    (hw : H w = 0) (hz : H z = 0) (hu : H u ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ ∧
    (∀ x y, S x = S y → G x = G y → H x = H y → x = y) := by
  let T : Space →ₗ[ℝ] Space :=
    (EuclideanSpace.projₗ 0).smulRight u +
      ((EuclideanSpace.projₗ 1).smulRight w + (EuclideanSpace.projₗ 2).smulRight z)
  have ev (p : Space) : T p = p 0 • u + (p 1 • w + p 2 • z) := rfl
  have kernel (p : Space) (s : S (T p) = 0) (g : G (T p) = 0) (h : H (T p) = 0) :
      p = 0 := by
    have a : p 0 = 0 := by simpa [ev, hw, hz, hu] using h
    simp only [ev, a, zero_smul, zero_add, map_add, map_smul, smul_eq_mul] at s g
    have det : 0 < S w * G z - S z * G w :=
      sub_pos.mpr ((mul_neg_of_pos_of_neg sz gw).trans (mul_pos sw gz))
    have b : p 1 = 0 := by
      refine (mul_eq_zero.mp (show p 1 * (S w * G z - S z * G w) = 0 from ?_)).resolve_right det.ne'
      calc
        _ = (p 1 * S w + p 2 * S z) * G z - (p 1 * G w + p 2 * G z) * S z := by ring
        _ = 0 := by rw [s, g]; simp
    have c : p 2 = 0 := by simpa [b, sz.ne'] using s
    ext i
    fin_cases i
    · exact a
    · exact b
    · exact c
  have onto : Function.Surjective T := by
    apply LinearMap.surjective_of_injective
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply kernel <;> rw [hp, map_zero]
  constructor
  · apply top_unique
    intro x _
    obtain ⟨p, rfl⟩ := onto x
    rw [ev]
    exact Submodule.mem_span_insert.mpr ⟨_, _, Submodule.mem_span_insert.mpr
      ⟨_, _, Submodule.mem_span_singleton.mpr ⟨p 2, rfl⟩, rfl⟩, rfl⟩
  · intro x y s g h
    obtain ⟨p, hp⟩ := onto (x - y)
    have zero := kernel p (by rw [hp, map_sub, s, sub_self])
      (by rw [hp, map_sub, g, sub_self]) (by rw [hp, map_sub, h, sub_self])
    exact sub_eq_zero.mp (by rw [← hp, zero, map_zero])

/-- Specialization to the transverse frame centered at the marked point d. -/
theorem triangle_frame {S G H : Space →ₗ[ℝ] ℝ} {d u w z : Space}
    (_ind : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0)
    (_sd : 0 < S d) (_gd : G d = 0) (_hd : H d = 0)
    (sw : 0 < S w) (sz : 0 < S z) (gw : G w < 0) (gz : 0 < G z)
    (hw : H w = 0) (hz : H z = 0) (hu : H u ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ ∧
    (∀ x y, S x = S y → G x = G y → H x = H y → x = y) :=
  triangle_frame_of_signs sw sz gw gz hw hz hu

end Tame.Directions
