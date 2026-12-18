module

public import Mathlib.Tactic.Tauto
public import Tame.StandardBraidView

@[expose] public section

/-! Adapted from StandardTorusProfiles.lean of the Fixed_Return project. -/
namespace Tame.OneHole.Extraction.SideDiagram
open Set
noncomputable section

noncomputable def triangleGauge (p : ScreenPlane) : ℝ := max (max (-p.1) (-p.2)) ((p.1+p.2)/14)
noncomputable def pentagonGauge (p : ScreenPlane) : ℝ :=
  max (max ((5*p.2-p.1)/12) (p.2/3)) (max ((5*p.1-2*p.2)/29) (min (-p.1) (-p.2)))

theorem gauges_pos {p : ScreenPlane} (pn : p ≠ 0) : 0 < triangleGauge p ∧ 0 < pentagonGauge p := by
  constructor
  · by_contra! h
    simp only [triangleGauge,max_le_iff] at h
    rcases h with ⟨⟨l,r⟩,k⟩
    apply pn; apply Prod.ext <;> change _ = (0:ℝ) <;> linarith
  · by_contra! h
    simp only [pentagonGauge,max_le_iff,min_le_iff] at h
    rcases h with ⟨⟨f,g⟩,j,k|k⟩ <;>
      apply pn <;> apply Prod.ext <;> change _ = (0:ℝ) <;> linarith

theorem gauges_continuous : Continuous triangleGauge ∧ Continuous pentagonGauge := by
  constructor
  · unfold triangleGauge; fun_prop
  · unfold pentagonGauge; fun_prop

theorem gauges_smul (p : ScreenPlane) {t : ℝ} (ht : 0 ≤ t) :
    triangleGauge (t • p) = t * triangleGauge p ∧
    pentagonGauge (t • p) = t * pentagonGauge p := by
  constructor <;>
    simp only [triangleGauge,pentagonGauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_max_of_nonneg _ _ ht,mul_min_of_nonneg _ _ ht] <;>
    ring_nf

private theorem max_level (a b c : ℝ) : max a b = c ↔ a ≤ c ∧ b ≤ c ∧ (a = c ∨ b = c) := by
  rw [max_eq_iff]
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> simp [h]
  · rintro ⟨h,j,rfl|rfl⟩ <;> simp [*]

theorem triangle_level (p : ScreenPlane) :
    triangleGauge p = 1 ↔
      -p.1 ≤ 1 ∧ -p.2 ≤ 1 ∧ (p.1+p.2)/14 ≤ 1 ∧
      (-p.1=1 ∨ -p.2=1 ∨ (p.1+p.2)/14=1) := by
  simp only [triangleGauge,max_level,max_le_iff]
  tauto

theorem pentagon_level (p : ScreenPlane) :
    pentagonGauge p = 1 ↔
      (5*p.2-p.1)/12 ≤ 1 ∧ p.2/3 ≤ 1 ∧ (5*p.1-2*p.2)/29 ≤ 1 ∧
      (-p.1 ≤ 1 ∨ -p.2 ≤ 1) ∧
      ((5*p.2-p.1)/12=1 ∨ p.2/3=1 ∨ (5*p.1-2*p.2)/29=1 ∨
        (-p.1=1 ∧ -p.1 ≤ -p.2) ∨ (-p.2=1 ∧ -p.2 ≤ -p.1)) := by
  unfold pentagonGauge
  generalize (5*p.2-p.1)/12 = A
  generalize p.2/3 = B
  generalize (5*p.1-2*p.2)/29 = C
  generalize -p.1 = D
  generalize -p.2 = E
  simp only [max_level,max_le_iff,min_le_iff,min_eq_iff]
  tauto

end
end Tame.OneHole.Extraction.SideDiagram
