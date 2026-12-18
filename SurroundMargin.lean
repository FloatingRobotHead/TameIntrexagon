module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Stability of surrounding under displacement of the center

For a fixed set of points, the centers admitting a supporting line form a
closed set. Project the closed incidence relation along the compact space
of unit normals. Neither compactness nor continuity of the family is needed.
-/
@[expose] public section
namespace Tame.Directions
open Set

theorem surround_margin {T : Type*} (g h : T → ℝ)
    (sur : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*g z + b*h z < 0) :
    ∃ ε > 0, ∀ x y : ℝ, |x| < ε → |y| < ε →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*(g z - x) + b*(h z - y) < 0 := by
  let E := Metric.sphere (0 : ℝ × ℝ) 1
  letI : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let Bad := ⋂ z : T, {p : X | 0 ≤
    p.2.val.1 * (g z - p.1.1) + p.2.val.2 * (h z - p.1.2)}
  have c : Continuous (fun p : X => p.2.val) := continuous_snd.subtype_val
  have closed : IsClosed Bad :=
    isClosed_iInter fun z => isClosed_le continuous_const
      ((c.fst.mul (continuous_const.sub continuous_fst.fst)).add
        (c.snd.mul (continuous_const.sub continuous_fst.snd)))
  have good : (0 : ℝ × ℝ) ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨⟨p,w⟩,hw,hp⟩
    change p = 0 at hp
    subst p
    have ne : w.val.1 ≠ 0 ∨ w.val.2 ≠ 0 := by
      by_contra! h0
      have eq : w.val = 0 := Prod.ext h0.1 h0.2
      have hn : ‖w.val‖ = 1 := by simp [E]
      simp [eq] at hn
    obtain ⟨z,hz⟩ := sur _ _ ne
    have hb := mem_iInter.mp hw z
    change 0 ≤ w.val.1 * (g z - 0) + w.val.2 * (h z - 0) at hb
    exact hz.not_ge (by simpa using hb)
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace Bad closed).isOpen_compl 0 good
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy a b hab
  have p : (x,y) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro hx hy
  have ne : (a,b) ≠ (0 : ℝ × ℝ) :=
    fun eq => hab.elim (fun ha => ha (congrArg Prod.fst eq)) (fun hb => hb (congrArg Prod.snd eq))
  have hp : 0 < ‖(a,b)‖ := norm_pos_iff.mpr ne
  have unit : ‖(a,b)‖⁻¹ • (a,b) ∈ E := by
    change dist (‖(a,b)‖⁻¹ • (a,b)) (0 : ℝ × ℝ) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  by_contra! no
  apply ball p
  refine ⟨((x,y),⟨_,unit⟩), mem_iInter.mpr (fun z => ?_),rfl⟩
  change 0 ≤ ‖(a,b)‖⁻¹ * a * (g z - x) + ‖(a,b)‖⁻¹ * b * (h z - y)
  simpa only [mul_add, ← mul_assoc] using mul_nonneg (inv_nonneg.mpr hp.le) (no z)

end Tame.Directions
