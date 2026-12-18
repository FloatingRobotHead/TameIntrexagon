module

public import SweepBehind
public import SliceFrame

@[expose] public section

/-!
# Converting the rear segment exclusion to a strict crossing

On the common plane the longitudinal and transverse forms determine the
point. If a point of the rear arc is on the axis at or ahead of P, then
P is on the segment joining the blended rear position to that point.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Topology Triangle
noncomputable section
variable {C : Set Space} {P M O G₀ : Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem behind_of_exclusion (off : H O ≠ d) (plane : ∀ F ∈ C, H F = d)
    (hp : H P = d) (hm : H M = d)
    (front : l (M-P) < 0) (axis : x (M-P) = 0) (side : ∃ A ∈ C, x (A-P) < 0)
    (excluded : ∀ F ∈ C, P ∉ segment ℝ M F) :
    ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0 := by
  obtain ⟨A,ha,neg⟩ := side
  rw [map_sub] at axis front neg
  have h := sub_neg.mp front
  have inj := (slice_frame (L := l) (D := x) off (plane A ha) hm hp
    (sub_eq_zero.mp axis) (sub_neg.mp neg).ne h.ne).2
  intro F hf on
  rw [map_sub] at on ⊢
  by_contra! bad
  have a : 0 < l P - l M := sub_pos.mpr h
  have b : 0 < l F - l M := sub_pos.mpr (h.trans_le (sub_nonneg.mp bad))
  apply excluded F hf
  rw [segment_eq_image']
  refine ⟨(l P-l M)/(l F-l M),⟨(div_pos a b).le,
    (div_le_one b).mpr (sub_le_sub (sub_nonneg.mp bad) le_rfl)⟩,?_⟩
  apply inj
  · rw [map_add,map_smul,map_sub,plane F hf,hm,hp,sub_self,smul_zero,add_zero]
  · rw [map_add,map_smul,map_sub,smul_eq_mul,div_mul_cancel₀ _ b.ne',add_sub_cancel]
  rw [map_add,map_smul,map_sub,sub_eq_zero.mp on,sub_eq_zero.mp axis,sub_self,smul_zero,add_zero]

theorem crossing_of_exclusion (cc : IsCompact C) (conn : IsPreconnected C)
    (straddle : (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)))
    (off : H O ≠ d) (plane : ∀ F ∈ C, H F = d) (hp : H P = d) (hm : H M = d)
    (front : l (M-P) < 0) (axis : x (M-P) = 0)
    (excluded : ∀ F ∈ C, P ∉ segment ℝ M F)
    (xg : x (G₀-P) = 0) (ahead : 0 < l (G₀-P)) :
    ∀ᶠ q : Space × Space in 𝓝 (P,G₀), ∃ F ∈ C,
      x (F-q.1) * l (q.2-q.1) = l (F-q.1) * x (q.2-q.1) ∧ l (F-P) < l (q.1-P) :=
  crossing_near cc conn straddle
    (behind_of_exclusion off plane hp hm front axis straddle.1 excluded) xg ahead

end
end Tame.Ray.Box.ScaleArray.Sweep
