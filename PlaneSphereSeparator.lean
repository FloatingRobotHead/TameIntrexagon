module

public import PlaneRadial
public import PlaneGeneric

@[expose] public section

/-!
# A separator simultaneously contained in a plane and a sphere after a chart change

The two prescribed points belong to different complementary components.
Every other point of the complement lies in one of those two components.
The separator is minimal among closed separators of the prescribed points.
-/
namespace Tame
open Set

theorem plane_sphere_separator_between (H : Space ≃ₜ Space) (a b : ℝ × ℝ) (ne : a ≠ b) :
    ∃ r ∈ Ioo (0:ℝ) ‖H (planePoint b) - H (planePoint a)‖,
      ∃ C ⊆ {x : ℝ × ℝ | ‖H (planePoint x) - H (planePoint a)‖ = r},
        IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ a b ∧
        (∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b) ∧
        ∀ z ∉ C, JoinedIn Cᶜ a z ∨ JoinedIn Cᶜ b z := by
  let f (x) := ‖H (planePoint x) - H (planePoint a)‖
  have cf : Continuous f :=
    ((H.continuous.comp planePoint_closed.continuous).sub continuous_const).norm
  have zero : f a = 0 := by simp [f]
  have ab : f a < f b := by
    rw [zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun e =>
      ne (planePoint_closed.injective (H.injective e.symm))))
  have h := plane_generic_separator f cf a b ab
    (fun r _ => plane_image_compact_level H (H (planePoint a)) r)
  rw [zero] at h
  exact h

theorem plane_sphere_separator (H : Space ≃ₜ Space) :
    ∃ r ∈ Ioo (0:ℝ) ‖H (planePoint (1,0)) - H 0‖,
      ∃ C ⊆ {x : ℝ × ℝ | ‖H (planePoint x) - H 0‖ = r},
        IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ 0 (1,0) ∧
        (∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ 0 (1,0)) ∧
        ∀ z ∉ C, JoinedIn Cᶜ 0 z ∨ JoinedIn Cᶜ (1,0) z := by
  simpa only [planePoint_zero] using
    plane_sphere_separator_between H 0 (1,0) (by simp [Prod.ext_iff])

end Tame
