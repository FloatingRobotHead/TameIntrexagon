module

public import CylinderBase
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-! The displacement of an equivariant map is periodic in the first two
variables. Its maximum on a fundamental box of height 2t varies continuously
with t, by rescaling a fixed compact box. -/
namespace Tame.Cylinder
open Set
noncomputable section

theorem slab_displacement (F : Total ≃ₜ Total)
    (h : ∀ (x : Total) (a b : ℤ),
      F (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) = F x + (((a:ℝ),(b:ℝ)),0)) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, 0 ≤ b t) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Total, |x.2| ≤ t → ‖F x - x‖ ≤ b t := by
  let B := (Icc (0:ℝ) 1 × Icc (0:ℝ) 1) × Icc (-1:ℝ) 1
  let φ (p : ℝ × B) : Total := ((p.2.1.1.val,p.2.1.2.val),p.2.2.val*p.1)
  have c : Continuous φ :=
    (continuous_snd.fst.fst.subtype_val.prodMk continuous_snd.fst.snd.subtype_val).prodMk
      (continuous_snd.snd.subtype_val.mul continuous_fst)
  let d : C(ℝ × B, Total) := ⟨fun p => F (φ p) - φ p,(F.continuous.comp c).sub c⟩
  refine ⟨fun t => ‖d.curry t‖,d.curry.continuous.norm,fun _ => norm_nonneg _,?_⟩
  intro t ht x hx
  let r (y : ℝ) : Icc (0:ℝ) 1 := ⟨Int.fract y,Int.fract_nonneg y,(Int.fract_lt_one y).le⟩
  have hy : |x.2 / t| ≤ 1 := by
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact hx
  let p : B := ((r x.1.1,r x.1.2),⟨x.2/t,abs_le.mp hy⟩)
  have e : φ (t,p) + ((((⌊x.1.1⌋:ℤ):ℝ),((⌊x.1.2⌋:ℤ):ℝ)), (0:ℝ)) = x := by
    refine Prod.ext (Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _)) ?_
    exact (add_zero _).trans (div_mul_cancel₀ _ ht.ne')
  rw [← e,h,add_sub_add_right_eq_sub]
  exact (d.curry t).norm_coe_le_norm p

theorem slab (F : Total ≃ₜ Total)
    (h : ∀ (x : Total) (a b : ℤ),
      F (x + (((a:ℝ),(b:ℝ)), (0:ℝ))) = F x + (((a:ℝ),(b:ℝ)),0)) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, 0 ≤ b t) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Total, |x.2| ≤ t → ‖(F x).1-x.1‖ ≤ b t := by
  obtain ⟨b,cb,nb,hb⟩ := slab_displacement F h
  exact ⟨b,cb,nb,fun t ht x hx => (norm_fst_le (F x - x)).trans (hb t ht x hx)⟩

end
end Tame.Cylinder
