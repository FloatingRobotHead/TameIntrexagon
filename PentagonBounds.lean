module

public import Tame.Model

@[expose] public section

/-!
# Uniform strict inequalities for the planar pentagon

The transverse errors are bounded by the product of the station and μ.
For the last inequality the sum of the two errors is absorbed by the
station separation δ and the common margin α. The ratio estimate does
not require a lower bound on the difference of the stations.
-/

namespace Tame.Triangle

private theorem xi_bounds {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    0 < Model.ξ μ s ∧ Model.ξ μ s < s*μ := by
  have pos : 0 < s := zero_lt_one.trans hs
  obtain ⟨lo,hi⟩ := Model.bounds_X hμ hs
  have px : 0 < Model.X μ s := by linarith only [lo,hμ]
  have l := (lt_div_iff₀ pos).mp px
  have h := (div_lt_iff₀ pos).mp hi
  rw [zero_mul] at l
  exact ⟨l, by rwa [mul_comm]⟩

theorem pentagon_bounds {p b d μ α B δ : ℝ} (ha : 0 < α) (ap : α ≤ p)
    (ap' : α ≤ 1-p) (hb : 1 < b) (hd : b+δ ≤ d) (hδ : 0 < δ) (db : d ≤ B)
    (hμ : 0 < μ) (ma : μ < α) (small : 2*B*B*μ < δ*α) :
    1 < b ∧ b < d ∧ p < 1 ∧ 0 < Model.ξ μ b ∧ 0 < Model.ξ μ d ∧
    Model.ξ μ d < d*p ∧
    (d-1)*Model.ξ μ b + (b-1)*Model.ξ μ d < (d-b)*(1-p) := by
  have bd := (lt_add_of_pos_right b hδ).trans_le hd
  have d0 : 0 < d := (zero_lt_one.trans hb).trans bd
  have B0 := d0.trans_le db
  obtain ⟨xb,xb'⟩ := xi_bounds hμ hb
  obtain ⟨xd,xd'⟩ := xi_bounds hμ (hb.trans bd)
  refine ⟨hb,bd,sub_pos.mp (ha.trans_le ap'),xb,xd,
    xd'.trans (mul_lt_mul_of_pos_left (ma.trans_le ap) d0),?_⟩
  have lb := mul_le_mul (show d-1 ≤ B by linarith only [db])
    (xb'.le.trans (mul_le_mul_of_nonneg_right (bd.le.trans db) hμ.le)) xb.le B0.le
  have ld := mul_le_mul (show b-1 ≤ B by linarith only [bd,db])
    (xd'.le.trans (mul_le_mul_of_nonneg_right db hμ.le)) xd.le B0.le
  have gap := mul_le_mul (show δ ≤ d-b by linarith only [hd]) ap' ha.le (sub_pos.mpr bd).le
  linarith only [lb,ld,small,gap]

/-- The estimate works for both possible orders of the two stations. -/
theorem ratio_bound_free {p b d μ α B : ℝ} (ha : 0 < α) (ap' : α ≤ 1-p)
    (hb : 1 < b) (hd : 1 < d) (db : d ≤ B) (hμ : 0 < μ) (ma : 2*μ < α) :
    0 < 1-p-Model.X μ b ∧ 0 < Model.ξ μ d + d*Model.X μ b ∧
    (Model.ξ μ d + d*Model.X μ b)/(1-p-Model.X μ b) ≤ (4*B)*(μ/α) := by
  have d0 := zero_lt_one.trans hd
  have B0 := d0.trans_le db
  obtain ⟨lo,hi⟩ := Model.bounds_X hμ hb
  obtain ⟨xd,xd'⟩ := xi_bounds hμ hd
  have xpos : 0 < Model.X μ b := by linarith only [lo,hμ]
  have den : α/2 < 1-p-Model.X μ b := by linarith only [ap',ma,hi]
  have pos := (half_pos ha).trans den
  have pp : 0 < 4*B*(μ/α) := mul_pos (mul_pos (by norm_num) B0) (div_pos hμ ha)
  refine ⟨pos,add_pos xd (mul_pos d0 xpos),(div_le_iff₀ pos).mpr ?_⟩
  calc
    Model.ξ μ d + d*Model.X μ b ≤ 2*B*μ := by
      linarith only [xd',mul_lt_mul_of_pos_left hi d0,mul_le_mul_of_nonneg_right db hμ.le]
    _ = 4*B*(μ/α)*(α/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left den.le pp.le

theorem ratio_bound {p b d μ α B : ℝ} (ha : 0 < α) (_ap : α ≤ p) (ap' : α ≤ 1-p)
    (hb : 1 < b) (bd : b < d) (db : d ≤ B) (hμ : 0 < μ) (ma : 2*μ < α) :
    0 < 1-p-Model.X μ b ∧ 0 < Model.ξ μ d + d*Model.X μ b ∧
    (Model.ξ μ d + d*Model.X μ b)/(1-p-Model.X μ b) ≤ (4*B)*(μ/α) :=
  ratio_bound_free ha ap' hb (hb.trans bd) db hμ ma

end Tame.Triangle
