module
public import Statement

/-!
# Extending a rim map along square rays

Normalize each nonzero direction to the square rim and send its radius
to the same radius on the image ray. The norm identity proves continuity
at the origin and recovers the radial coordinate in the injectivity proof.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

theorem extend_rim_map {k : Plane → Plane} (cont : ContinuousOn k (range rim))
    (inj : InjOn k (range rim)) (sub : MapsTo k (range rim) (range rim)) :
    ∃ K : Plane → Plane, Continuous K ∧ Injective K ∧ (∀ x, ‖K x‖ = ‖x‖) ∧
      EqOn K k (range rim) ∧ (∀ x, 0 < ‖x‖ → K x = ‖x‖ • k (‖x‖⁻¹ • x)) := by
  let d : Plane → Plane := fun x => ‖x‖⁻¹ • x
  let K : Plane → Plane := fun x => ‖x‖ • k (d x)
  have zero : K 0 = 0 := by simp [K]
  have mem (x : Plane) (h : 0 < ‖x‖) : d x ∈ range rim :=
    ⟨angle x h,rim_angle x h⟩
  have nr (x : Plane) : ‖K x‖ = ‖x‖ := by
    by_cases e : x = 0
    · rw [e,zero]
    obtain ⟨s,hs⟩ := sub (mem x (norm_pos_iff.mpr e))
    rw [show K x = ‖x‖ • k (d x) from rfl,norm_smul_of_nonneg (norm_nonneg x),← hs,
      rim_norm,mul_one]
  refine ⟨K,continuous_iff_continuousAt.mpr ?_,?_,nr,?_,fun _ _ => rfl⟩
  · intro x
    by_cases e : x = 0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε,hε,fun y hy => ?_⟩
      rwa [zero,dist_zero_right,nr,← dist_zero_right]
    have pos := norm_pos_iff.mpr e
    have cd : ContinuousAt d x :=
      (continuousAt_id.norm.inv₀ pos.ne').smul continuousAt_id
    have lim : Tendsto d (𝓝 x) (𝓝[range rim] (d x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cd,(continuousAt_id.norm.eventually
        (lt_mem_nhds pos)).mono fun y hy => mem y hy⟩
    have ck : ContinuousAt (k ∘ d) x := (cont _ (mem x pos)).tendsto.comp lim
    exact continuousAt_id.norm.smul ck
  · intro x y h
    have eq : ‖x‖ = ‖y‖ := (nr x).symm.trans ((congrArg norm h).trans (nr y))
    by_cases e : x = 0
    · rw [e,norm_zero] at eq
      exact e.trans (norm_eq_zero.mp eq.symm).symm
    have pos := norm_pos_iff.mpr e
    have pos' : 0 < ‖y‖ := eq ▸ pos
    have same : k (d x) = k (d y) := by
      have a := congrArg (fun z => ‖x‖⁻¹ • z) h
      simpa only [K,← eq,inv_smul_smul₀ pos.ne'] using a
    have dir := inj (mem x pos) (mem y pos') same
    have back := congrArg (fun z => ‖x‖ • z) dir
    simpa only [d,← eq,smul_inv_smul₀ pos.ne'] using back
  · rintro _ ⟨s,rfl⟩
    simp [K,d]

end
end WeakSakuma
end
