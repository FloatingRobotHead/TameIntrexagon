module

public import CylinderBase
public import AuxAmbientRegular
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Anisotropic rescaling for a homeomorphism with bounded vertical
displacement and horizontal displacement bounded on each slab.
The bounds for successive slabs can grow arbitrarily fast. -/
namespace Tame.Cylinder
open Filter Topology Set
noncomputable section

def Control (F : Total ≃ₜ Total) (b : ℝ → ℝ) (B : ℝ) : Prop :=
  (∀ x : Total, |(F x).2 - x.2| ≤ B) ∧
  ∀ t : ℝ, 0 < t → ∀ x : Total, |x.2| ≤ t → ‖(F x).1 - x.1‖ ≤ b t

def rate (b : ℝ → ℝ) (s : ℝ) := s / (1 + (1-s)*b ((s^2)⁻¹))

variable {b : ℝ → ℝ} {B : ℝ} {F : Total ≃ₜ Total}

private theorem denom_pos (nb : ∀ x, 0 ≤ b x) (s : Time) :
    0 < 1 + (1-s.val)*b ((s.val^2)⁻¹) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr s.property.2) (nb _))

private theorem rate_pos (nb : ∀ x, 0 ≤ b x) {s : Time} (hs : s.val ≠ 0) :
    0 < rate b s.val :=
  div_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) (denom_pos nb s)

private theorem rate_est (nb : ∀ x, 0 ≤ b x) (s : Time) (hs : s.val < 1/2) :
    rate b s.val * b ((s.val^2)⁻¹) ≤ s.val * 2 := by
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (denom_pos nb s),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ s.property.1
  nlinarith [nb ((s.val^2)⁻¹)]

def dilate (r s : ℝ) (x : Total) : Total := (r • x.1, s * x.2)

private theorem undo {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (x : Total) :
    dilate r s (dilate r⁻¹ s⁻¹ x) = x := by
  simp [dilate,smul_inv_smul₀ hr,hs]

private theorem reverse {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (x : Total) :
    dilate r⁻¹ s⁻¹ (dilate r s x) = x := by
  simpa using undo (inv_ne_zero hr) (inv_ne_zero hs) x

def offset (F : Total ≃ₜ Total) (b : ℝ → ℝ) (s : Time) (x : Total) : Total :=
  let y := dilate (rate b s.val)⁻¹ s.val⁻¹ x
  dilate (rate b s.val) s.val (F y - y)

def shrink (F : Total ≃ₜ Total) (b : ℝ → ℝ) (s : Time) (x : Total) :=
  x + offset F b s x

theorem shrink_zero (x : Total) : shrink F b 0 x = x := by
  simp [shrink,offset,dilate,rate]

theorem shrink_one (x : Total) : shrink F b 1 x = F x := by
  ext <;> simp [shrink,offset,dilate,rate]

private theorem shrink_ne (nb : ∀ x, 0 ≤ b x) {s : Time} (hs : s.val ≠ 0) (x : Total) :
    shrink F b s x = dilate (rate b s.val) s.val
      (F (dilate (rate b s.val)⁻¹ s.val⁻¹ x)) := by
  have sub (u v : Total) (r z : ℝ) : dilate r z (u - v) = dilate r z u - dilate r z v := by
    simp [dilate,smul_sub,mul_sub]
  unfold shrink offset
  dsimp only
  rw [sub,undo (rate_pos nb hs).ne' hs,add_sub_cancel]

theorem shrink_comp (nb : ∀ x, 0 ≤ b x) (s : Time) (x : Total) :
    shrink F.symm b s (shrink F b s x) = x := by
  by_cases hs : s.val = 0
  · have eq : s = 0 := Subtype.ext hs
    rw [eq,shrink_zero,shrink_zero]
  have hr := (rate_pos nb hs).ne'
  rw [shrink_ne nb hs,shrink_ne nb hs,reverse hr hs,F.symm_apply_apply,undo hr hs]

private theorem offset_bound (nb : ∀ x, 0 ≤ b x) (h : Control F b B)
    (s : Time) (x : Total) (small : s.val < 1/2) (inside : s.val * |x.2| < 1) :
    ‖offset F b s x‖ ≤ s.val * max 2 B := by
  by_cases hz : s.val = 0
  · simp [offset,dilate,rate,hz]
  have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hz)
  let y := dilate (rate b s.val)⁻¹ s.val⁻¹ x
  have hy : |y.2| ≤ (s.val^2)⁻¹ := by
    change |s.val⁻¹ * x.2| ≤ _
    rw [abs_mul,abs_inv,abs_of_pos hs,sq,mul_inv]
    exact mul_le_mul_of_nonneg_left (by
      rw [←one_div,le_div_iff₀ hs,mul_comm]; exact inside.le) (by positivity)
  change ‖(rate b s.val • ((F y).1-y.1),s.val*((F y).2-y.2))‖ ≤ _
  rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg (rate_pos nb hz).le,Real.norm_eq_abs,
    abs_mul,abs_of_pos hs]
  apply max_le
  · exact (mul_le_mul_of_nonneg_left (h.2 _ (by positivity) y hy) (rate_pos nb hz).le).trans
      ((rate_est nb s small).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hs.le))
  · exact mul_le_mul_of_nonneg_left ((h.1 y).trans (le_max_right _ _)) hs.le


theorem shrink_cont (cb : Continuous b) (nb : ∀ x, 0 ≤ b x) (h : Control F b B) :
    Continuous (fun p : Time × Total => shrink F b p.1 p.2) := by
  let D := fun p : Time × Total => offset F b p.1 p.2
  suffices c : Continuous D from continuous_snd.add c
  rw [continuous_iff_continuousAt]
  intro p
  have ct : Continuous (fun z : Time × Total => z.1.val) := continuous_fst.subtype_val
  by_cases ht : p.1.val = 0
  · have dp : D p = 0 := by simp [D,offset,dilate,rate,ht]
    rw [ContinuousAt,dp]
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have c₁ : Continuous (fun z : Time × Total => z.1.val * |z.2.2|) := ct.mul continuous_snd.snd.abs
    have c₂ : Continuous (fun z : Time × Total => z.1.val * max 2 B) := ct.mul continuous_const
    have sm : p.1.val < 1/2 := by rw [ht]; norm_num
    have ins : p.1.val * |p.2.2| < 1 := by simp [ht]
    have lt : p.1.val * max 2 B < ε := by simpa [ht]
    filter_upwards [(ct.tendsto p).eventually_lt_const sm,
      (c₁.tendsto p).eventually_lt_const ins,(c₂.tendsto p).eventually_lt_const lt] with z hs hi hz
    rw [dist_zero_right]
    exact (offset_bound nb h z.1 z.2 hs hi).trans_lt hz
  have cr : ContinuousAt (fun z : Time × Total => rate b z.1.val) p :=
    ct.continuousAt.div (continuousAt_const.add ((continuousAt_const.sub ct.continuousAt).mul
      (cb.continuousAt.comp ((ct.continuousAt.pow 2).inv₀ (pow_ne_zero 2 ht)))))
      (denom_pos nb p.1).ne'
  have cy : ContinuousAt (fun z : Time × Total =>
      dilate (rate b z.1.val)⁻¹ z.1.val⁻¹ z.2) p :=
    ((cr.inv₀ (rate_pos nb ht).ne').smul continuous_snd.fst.continuousAt).prodMk_nhds
      ((ct.continuousAt.inv₀ ht).mul continuous_snd.snd.continuousAt)
  have cd := (F.continuous.continuousAt.comp cy).sub cy
  exact (cr.smul cd.fst).prodMk_nhds (ct.continuousAt.mul cd.snd)

end
end Tame.Cylinder
