module

public import Tame.Statement
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A transverse coordinate frame

Choose a nonzero coordinate of the marked point. Its two minors with
the remaining coordinates give linear coordinates relative to that
point on the affine plane L = 1.
-/

namespace Tame.Directions

theorem transverse_frame (d : Space) (L : Space →ₗ[ℝ] ℝ) (hd : L d = 1) :
    ∃ X Y : Space →ₗ[ℝ] ℝ, X d = 0 ∧ Y d = 0 ∧
      (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • X + b • Y ≠ 0) ∧
      (∀ z : Space, L z = 1 → Y z = 0 → X z = 0 → z = d) := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    have dz : d = 0 := by ext i; exact h i
    simp [dz] at hd
  have three : ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨j, k, ij, ik, jk, all⟩ := three i
  let F (l : Fin 3) : Space →ₗ[ℝ] ℝ :=
    d i • EuclideanSpace.projₗ l - d l • EuclideanSpace.projₗ i
  have eval (l : Fin 3) (z : Space) : F l z = d i * z l - d l * z i := rfl
  have van (l : Fin 3) : F l d = 0 := by rw [eval, mul_comm, sub_self]
  refine ⟨F j, F k, van j, van k, ?_, ?_⟩
  · intro a b hab heq
    have atSingle (l : Fin 3) :
        a * F j (EuclideanSpace.single l 1) + b * F k (EuclideanSpace.single l 1) = 0 :=
      DFunLike.congr_fun heq (EuclideanSpace.single l 1)
    rcases hab with ha | hb
    · simpa [eval, ij, jk.symm, hi, ha] using atSingle j
    · simpa [eval, ik, jk, hi, hb] using atSingle k
  · intro z hz hy hx
    have prop : d i • z = z i • d := by
      ext l
      change d i * z l = z i * d l
      rw [mul_comm (z i)]
      rcases all l with rfl | rfl | rfl
      · rfl
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp hy
    have same : d i = z i := by simpa [hz, hd] using congrArg L prop
    rw [← same] at prop
    exact (smul_right_injective Space hi) prop

private theorem det_zero {i j k l a b : ℝ} (det : i*l - j*k ≠ 0)
    (h : i*a + j*b = 0) (h' : k*a + l*b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · refine (mul_eq_zero.mp (show (i*l - j*k)*a = 0 from ?_)).resolve_left det
    calc
      _ = l*(i*a + j*b) - j*(k*a + l*b) := by ring
      _ = 0 := by rw [h, h']; simp
  · refine (mul_eq_zero.mp (show (i*l - j*k)*b = 0 from ?_)).resolve_left det
    calc
      _ = i*(k*a + l*b) - k*(i*a + j*b) := by ring
      _ = 0 := by rw [h, h']; simp

/-- An invertible change of the transverse coordinates preserves the frame. -/
theorem transverse_reframe {d : Space} {L X Y : Space →ₗ[ℝ] ℝ}
    (hx : X d = 0) (hy : Y d = 0)
    (ind : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • X + b • Y ≠ 0)
    (uniq : ∀ z : Space, L z = 1 → Y z = 0 → X z = 0 → z = d)
    {i j k l : ℝ} (det : i*l - j*k ≠ 0) :
    let U := i • X + j • Y
    let V := k • X + l • Y
    U d = 0 ∧ V d = 0 ∧
      (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • U + b • V ≠ 0) ∧
      (∀ z : Space, L z = 1 → V z = 0 → U z = 0 → z = d) := by
  intro U V
  refine ⟨by simp [U, hx, hy], by simp [V, hx, hy], ?_, ?_⟩
  · intro a b hab heq
    have nz : i*a + k*b ≠ 0 ∨ j*a + l*b ≠ 0 := by
      by_contra! h
      obtain ⟨ha, hb⟩ := det_zero (i := i) (j := k) (k := j) (l := l) (by rwa [mul_comm k j]) h.1 h.2
      exact hab.elim (· ha) (· hb)
    apply ind _ _ nz
    rw [← heq]
    ext z
    change (i*a + k*b)*X z + (j*a + l*b)*Y z =
      a*(i*X z + j*Y z) + b*(k*X z + l*Y z)
    ring
  · intro z hz hv hu
    obtain ⟨zx, zy⟩ := det_zero (a := X z) (b := Y z) det hu hv
    exact uniq z hz zy zx

end Tame.Directions
