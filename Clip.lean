module

public import WeakSakuma

/-! # Clipping a normal square at a variable radius -/
@[expose] public section
namespace WeakSakuma
open Radial
noncomputable section

def clip (r : ℝ) (p : ℝ × ℝ) :=
  (max (-r) (min r p.1),max (-r) (min r p.2))

theorem clip_coord {r : ℝ} (a : 0 ≤ r) (x : ℝ) :
    ‖max (-r) (min r x)‖ = min r ‖x‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases h : x ≤ -r
  · rw [max_eq_left (le_trans (min_le_right _ _) h),abs_neg,abs_of_nonneg a,
      abs_of_nonpos (by linarith : x ≤ 0),min_eq_left (by linarith)]
  by_cases k : r ≤ x
  · rw [min_eq_left k,max_eq_right (by linarith),abs_of_nonneg a,
      abs_of_nonneg (a.trans k),min_eq_left k]
  rw [min_eq_right (le_of_not_ge k),max_eq_right (le_of_not_ge h),
    min_eq_right (abs_le.mpr ⟨le_of_not_ge h,le_of_not_ge k⟩)]

theorem clip_norm {r : ℝ} {p : ℝ × ℝ} (a : 0 ≤ r) (b : r ≤ 1) (h : ‖p‖ = 1) :
    ‖clip r p‖ = r := by
  rw [Prod.norm_def] at h
  change ‖(max (-r) (min r p.1),max (-r) (min r p.2))‖ = r
  simp only [Prod.norm_def,clip_coord a]
  rw [← min_max_distrib_left,h,min_eq_left b]

theorem clip_cont : Continuous (fun q : ℝ × ℝ × ℝ => clip q.1 q.2) := by
  unfold clip
  fun_prop

theorem clip_zero (p : ℝ × ℝ) : clip 0 p = 0 := by
  simp [clip]

theorem clip_one {p : ℝ × ℝ} (h : ‖p‖ = 1) : clip 1 p = p := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h.le
  obtain ⟨l₁,u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂,u₂⟩ := abs_le.mp h₂
  rw [clip,min_eq_right u₁,min_eq_right u₂,max_eq_right l₁,max_eq_right l₂]

theorem rim_angle_cont {X : Type} [TopologicalSpace X] {f : X → ℝ × ℝ}
    (c : Continuous f) (h : ∀ x, ‖f x‖ = 1) :
    Continuous (fun x => angle (f x) (by rw [h]; norm_num)) :=
  square.symm.continuous.comp (((c.norm.inv₀ (fun x => by rw [h]; norm_num)).smul c).subtype_mk _)

end
end WeakSakuma
end
