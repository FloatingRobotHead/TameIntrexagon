module

public import SquareCrossing
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-!
# Paths past a compact totally disconnected planar set

An arbitrarily narrow parallelogram over the chord has its two short
sides in the complement of the obstacle. Convexity puts the whole
parallelogram in the domain. Pulling back to its parameter square
preserves total disconnectedness, by injectivity.
-/
namespace Tame
open Set Topology Filter
noncomputable section

private theorem transverse_axis {x y : ℝ × ℝ} (h : x ≠ y) :
    ∃ w : ℝ × ℝ, ∀ a b c d : ℝ,
      a • (y-x) + b • w = c • (y-x) + d • w → a = c ∧ b = d := by
  by_cases hx : x.1 = y.1
  · have hy : y.2 - x.2 ≠ 0 := sub_ne_zero.mpr (fun e => h (Prod.ext hx e.symm))
    refine ⟨(1,0), fun a b c d e => ?_⟩
    rw [Prod.ext_iff] at e
    change a * (y.1-x.1) + b * 1 = c * (y.1-x.1) + d * 1 ∧
      a * (y.2-x.2) + b * 0 = c * (y.2-x.2) + d * 0 at e
    simp only [hx,sub_self,mul_zero,mul_one,zero_add,add_zero] at e
    exact ⟨mul_right_cancel₀ hy e.2,e.1⟩
  · refine ⟨(0,1), fun a b c d e => ?_⟩
    rw [Prod.ext_iff] at e
    change a * (y.1-x.1) + b * 0 = c * (y.1-x.1) + d * 0 ∧
      a * (y.2-x.2) + b * 1 = c * (y.2-x.2) + d * 1 at e
    simp only [mul_zero,mul_one,add_zero] at e
    have eq : a = c := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hx)) e.1
    subst c
    exact ⟨rfl,add_left_cancel e.2⟩

theorem plane_join
    {U A : Set (ℝ × ℝ)} (op : IsOpen U) (cv : Convex ℝ U) (hc : IsCompact A)
    (hd : IsTotallyDisconnected A) {x y : ℝ × ℝ} (hx : x ∈ U \ A) (hy : y ∈ U \ A) :
    JoinedIn (U \ A) x y := by
  by_cases h : x = y
  · subst y
    exact JoinedIn.refl hx
  obtain ⟨w,hw⟩ := transverse_axis h
  have avoid : IsOpen (U \ A) := op.sdiff hc.isClosed
  have near (q : ℝ × ℝ) (hq : q ∈ U \ A) :
      ∀ᶠ r : ℝ in 𝓝 0, q + r • w ∈ U \ A := by
    have c : Continuous (fun r : ℝ => q + r • w) := by fun_prop
    exact c.continuousAt.eventually (avoid.mem_nhds (by simpa using hq))
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp ((near x hx).and (near y hy))
  let z (t : Time) := ((r/2)*t.val) • w
  have ends (t : Time) : x + z t ∈ U \ A ∧ y + z t ∈ U \ A := by
    apply good
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) t.property.1)]
    nlinarith [t.property.2]
  let f (p : Time × Time) := x + (p.1.val • (y - x) + z p.2)
  have cf : Continuous f := by unfold f z; fun_prop
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    obtain ⟨ac,bd⟩ := hw a ((r/2)*b.val) c ((r/2)*d.val) (add_left_cancel eq)
    exact Prod.ext (Subtype.ext ac)
      (Subtype.ext (mul_left_cancel₀ (by positivity : r/2 ≠ 0) bd))
  have left (t : Time) : f (0,t) = x + z t := by simp [f]
  have right (t : Time) : f (1,t) = y + z t := by simp [f]; abel
  have inside (p : Time × Time) : f p ∈ U := by
    have eq : f p = (1-p.1.val) • (x + z p.2) + p.1.val • (y + z p.2) := by
      unfold f
      module
    rw [eq]
    exact cv (ends p.2).1.1 (ends p.2).2.1 (sub_nonneg.mpr p.1.property.2) p.1.property.1
      (sub_add_cancel _ _)
  have td : IsTotallyDisconnected (f ⁻¹' A) := by
    intro B sub conn a ha b hb
    apply inj
    exact hd (f '' B) (image_subset_iff.mpr sub) (conn.image f cf.continuousOn)
      (mem_image_of_mem f ha) (mem_image_of_mem f hb)
  have sides (t : Time) : (0,t) ∉ f ⁻¹' A ∧ (1,t) ∉ f ⁻¹' A := by
    rw [mem_preimage,mem_preimage,left,right]
    exact ⟨(ends t).1.2,(ends t).2.2⟩
  have path := (square_crossing _ (hc.isClosed.preimage cf).isCompact td sides).map cf.continuousOn
  rw [left,right,show z 0 = 0 by simp [z],add_zero,add_zero] at path
  apply path.mono
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨inside p,hp⟩

end
end Tame
