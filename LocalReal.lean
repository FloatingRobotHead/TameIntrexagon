module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Monotone.Union
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Extend a locally injective real coordinate, continuing affinely
on the two rays outside a closed interval of injectivity. -/
namespace Tame
open Set Filter Topology

private theorem extend_increasing {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (m : StrictMonoOn f (Icc a b)) :
    ∃ h : ℝ ≃ₜ ℝ, EqOn h f (Icc a b) ∧ ∀ t > b, h t = t + (f b-b) := by
  let g (t : ℝ) := if t < a then t + (f a-a) else if b < t then t + (f b-b) else f t
  have mid : EqOn g f (Icc a b) := fun t ht => by
    simp only [g,if_neg ht.1.not_gt,if_neg ht.2.not_gt]
  have left (t) (ht : t ≤ a) : g t = t + (f a-a) := by
    rcases ht.eq_or_lt with rfl|lt
    · rw [mid (left_mem_Icc.mpr ab),add_sub_cancel]
    exact if_pos lt
  have right (t) (ht : b ≤ t) : g t = t + (f b-b) := by
    rcases ht.eq_or_lt with rfl|lt
    · rw [mid (right_mem_Icc.mpr ab),add_sub_cancel]
    simp only [g,if_neg (ab.trans lt.le).not_gt,if_pos lt]
  have inc : StrictMono g := by
    have ml : StrictMonoOn g (Iic a) := by
      intro t ht u hu lt
      rw [left _ ht,left _ hu]
      exact add_lt_add_left lt _
    have mr : StrictMonoOn g (Ici b) := by
      intro t ht u hu lt
      rw [right _ ht,right _ hu]
      exact add_lt_add_left lt _
    have mm : StrictMonoOn g (Icc a b) := by
      intro t ht u hu lt
      rw [mid ht,mid hu]
      exact m ht hu lt
    have h := ml.union mm isGreatest_Iic (isLeast_Icc ab)
    rw [Iic_union_Icc_eq_Iic ab] at h
    exact h.Iic_union_Ici mr
  have sur : Function.Surjective g := by
    intro y
    rcases le_total y (f a) with lo|lo
    · exact ⟨y - (f a-a),by rw [left _ (by linarith),sub_add_cancel]⟩
    rcases le_total (f b) y with hi|hi
    · exact ⟨y - (f b-b),by rw [right _ (by linarith),sub_add_cancel]⟩
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc ab cf (show y ∈ Icc (f a) (f b) from ⟨lo,hi⟩)
    exact ⟨t,(mid ht).trans e⟩
  exact ⟨(inc.orderIsoOfSurjective g sur).toHomeomorph,mid,fun t ht => right _ ht.le⟩

theorem extend_local_real (f : ℝ → ℝ) (cf : Continuous f) (x : ℝ)
    (inj : ∃ U ∈ 𝓝 x, Set.InjOn f U) :
    ∃ h : ℝ ≃ₜ ℝ, (h =ᶠ[𝓝 x] f) ∧ ∃ (a b B : ℝ), a ≠ 0 ∧ ∀ t > B, h t = a*t + b := by
  obtain ⟨U,hU,hi⟩ := inj
  obtain ⟨a,b,hx,n,sub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  have ab := hx.1.trans hx.2
  rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' ab (hi.mono sub) with m|m
  · obtain ⟨h,e,t⟩ := extend_increasing ab cf.continuousOn m
    exact ⟨h,mem_of_superset n (fun _ ht => e ht),1,f b-b,b,one_ne_zero,fun z hz => by
      rw [one_mul,t _ hz]⟩
  obtain ⟨h,e,t⟩ := extend_increasing ab cf.neg.continuousOn
    (fun _ hs _ ht lt => neg_lt_neg (m hs ht lt))
  refine ⟨h.trans (Homeomorph.neg ℝ),?_, -1, -(-f b-b), b, neg_ne_zero.mpr one_ne_zero,?_⟩
  · filter_upwards [n] with z hz
    change -h z = f z
    rw [e hz]
    simp only [Pi.neg_apply, neg_neg]
  intro z hz
  change -h z = _
  rw [t _ hz]
  simp only [Pi.neg_apply]
  ring

end Tame
