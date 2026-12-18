module

public import PairShear
public import PairPhase
public import PairRotation
public import PairScale

@[expose] public section

/-! Straightening two arcs with a common height coordinate by ambient motion. -/
namespace Tame.PairArc
open Set Filter Topology

theorem straighten (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g)
    (nz : ∀ t, f t ≠ g t ↔ t ∈ Ioo (-1:ℝ) 1) :
    Motion (curve f g)
      (curve (fun t => (Real.sqrt (1-t^2) : ℂ)) (fun t => -(Real.sqrt (1-t^2) : ℂ))) := by
  let h (t : ℝ) := (f t - g t)/2
  have ch : Continuous h := by unfold h; fun_prop
  have nh (t : ℝ) : h t ≠ 0 ↔ t ∈ Ioo (-1:ℝ) 1 := by
    simpa [h,sub_eq_zero] using nz t
  obtain ⟨θ,ct,act⟩ := phase h ch nh
  have tc (t) (ne : h t ≠ 0) : ContinuousAt θ t :=
    ct.continuousAt (isOpen_Ioo.mem_nhds ((nh t).mp ne))
  refine (center f g cf cg).trans ((rotate h ch θ tc act).trans ?_)
  refine scale (fun t => ‖h t‖) (fun t => Real.sqrt (1-t^2)) ch.norm
    (by fun_prop) (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) ?_
  intro t
  rw [norm_eq_zero,Real.sqrt_eq_zero']
  have u := nh t
  rw [← not_iff_not,not_le,sub_pos]
  exact u.trans ((sq_lt_one_iff_abs_lt_one t).trans abs_lt).symm

end Tame.PairArc
