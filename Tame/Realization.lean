module

public import Mathlib.Tactic.LinearCombination
public import Tame.Affine
public import Tame.Cyclic

@[expose] public section
/-!
# Realizing signed planar lifts by points of the unchanged knot

This is the approximation argument from Sections 3 and 9. All limits
below are pointwise at the six fixed parameters. The target is the
ambient-isotopy statement for the original curve, with either chirality.
-/
namespace Tame.Realization
open Set Filter Topology
noncomputable section

/-- Rescale the coordinate normal to H = a, leaving the plane fixed. -/
def scale (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (r : ℝ) : Space →ᵃ[ℝ] Space where
  toFun x := x + ((r-1) * (H x - a)) • n
  linear := LinearMap.id + (r-1) • H.smulRight n
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, map_add]
    module

theorem scale_cancel (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    {r s : ℝ} (hs : r*s = 1) (x : Space) :
    scale H a n r (scale H a n s x) = x := by
  change (x + ((s-1)*(H x-a)) • n) +
    ((r-1)*(H (x + ((s-1)*(H x-a)) • n)-a)) • n = x
  rw [map_add, map_smul, hn, smul_eq_mul, mul_one, add_assoc, ← add_smul]
  have e : (s-1)*(H x-a)+(r-1)*(H x+(s-1)*(H x-a)-a) = 0 := by
    linear_combination (H x - a) * hs
  rw [e, zero_smul, add_zero]

def dilation (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (r : ℝ) (hr : r ≠ 0) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := scale H a n r)
    ⟨Function.LeftInverse.injective (g := scale H a n r⁻¹)
        (scale_cancel H a n hn (inv_mul_cancel₀ hr)),
      Function.RightInverse.surjective (g := scale H a n r⁻¹)
        (scale_cancel H a n hn (mul_inv_cancel₀ hr))⟩

/-- Even if there are infinitely many zeros, every sufficiently small
multiple of an admitted height occurs in this parameter neighborhood. -/
theorem realize_one {g : ℝ → ℝ} (cg : Continuous g) {t z : ℝ} (gt : g t = 0)
    (sign : z ≠ 0 → ∃ᶠ s in 𝓝 t, 0 < g s * z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s, dist s t < ε ∧ g s = r * z := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun r => ⟨t, by simpa, by simp [gt,hz]⟩
  obtain ⟨s, hs, hball⟩ := ((sign hz).and_eventually
    (Metric.ball_mem_nhds t he)).exists
  have c : Continuous (fun x => g x * z) := cg.mul continuous_const
  have l : ∀ᶠ r in 𝓝 (0 : ℝ), r * z * z < g s * z :=
    (show Continuous (fun r : ℝ => r*z*z) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hs)
  filter_upwards [l.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
  have hr0 : 0 < r := hr'
  have lo : g t * z ≤ r * z * z := by
    rw [gt,zero_mul,mul_assoc]
    exact mul_nonneg hr0.le (mul_self_nonneg z)
  obtain ⟨x,hx,e⟩ := (convex_ball t ε).isPreconnected.intermediate_value
      (Metric.mem_ball_self he) hball c.continuousOn (show r*z*z ∈ Icc _ _ from ⟨lo,hr.le⟩)
  exact ⟨x,hx,mul_right_cancel₀ hz e⟩

theorem stable_times {t : Fin 6 → ℝ} (ord : StrictMono t) (span : t 5 < t 0 + 1) :
    ∀ᶠ u in 𝓝 t, StrictMono u ∧ u 5 < u 0 + 1 := by
  have all : ∀ᶠ u in 𝓝 t, ∀ i j : Fin 6, i < j → u i < u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt (ord hij)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact (all.and ((continuous_apply 5).continuousAt.eventually_lt
    ((continuous_apply 0).add continuous_const).continuousAt span)).mono
      fun _ h => ⟨fun i j => h.1 i j,h.2⟩

theorem realize_lift (K : Knot) (t : Fin 6 → ℝ) (ord : StrictMono t) (span : t 5 < t 0 + 1)
    (H : Space →ₗ[ℝ] ℝ) (a : ℝ) (n : Space) (hn : H n = 1)
    (plane : ∀ i, H (K.curve (t i)) = a) (z : Fin 6 → ℝ)
    (signs : ∀ i, z i ≠ 0 → ∃ᶠ s in 𝓝 (t i), 0 < (H (K.curve s) - a) * z i)
    (lift : TrefoilHexagon (fun i => K.curve (t i) + z i • n)) :
    HasTrefoilHexagon K := by
  let g := fun s => H (K.curve s) - a
  have cg : Continuous g := (H.continuous_of_finiteDimensional.comp K.continuous).sub
      continuous_const
  have gt (i) : g (t i) = 0 := sub_eq_zero.mpr (plane i)
  let v := fun u : Fin 6 → ℝ => fun i => K.curve (u i) + (z i - g (u i)) • n
  have cv : Continuous v := continuous_pi fun i =>
    (K.continuous.comp (continuous_apply i)).add
      ((continuous_const.sub (cg.comp (continuous_apply i))).smul continuous_const)
  have base : TrefoilHexagon (v t) := by simpa only [v,gt,sub_zero] using lift
  have good : ∀ᶠ u in 𝓝 t, (StrictMono u ∧ u 5 < u 0 + 1) ∧ TrefoilHexagon (v u) :=
    (stable_times ord span).and (cv.continuousAt.eventually base.stable)
  obtain ⟨ε,he,within⟩ := Metric.eventually_nhds_iff.mp good
  have joint : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∃ s, dist s (t i) < ε ∧ g s = r * z i :=
    eventually_all.mpr fun i => realize_one cg (gt i) (signs i) he
  obtain ⟨r,hr,hr'⟩ := (joint.and self_mem_nhdsWithin).exists
  have pos : 0 < r := hr'
  choose u close heights using hr
  obtain ⟨⟨increasing,width⟩,knot⟩ := within ((dist_pi_lt_iff he).mpr close)
  let E := dilation H a n hn r pos.ne'
  have eq : E ∘ (v u) = K.curve ∘ u := by
    funext i
    change (K.curve (u i) + (z i - g (u i)) • n) +
      ((r-1) * (H (K.curve (u i) + (z i - g (u i)) • n) - a)) • n = K.curve (u i)
    rw [map_add, map_smul, hn, smul_eq_mul, mul_one, add_assoc, ← add_smul]
    have h : H (K.curve (u i)) - a = r * z i := heights i
    rw [heights, show H (K.curve (u i)) = r * z i + a by linarith]
    module
  have original := knot.affine E
  rw [eq] at original
  obtain ⟨emb,m,iso⟩ := original
  exact hexagon_of_cyclic_source_order K u increasing width emb m iso

end
end Tame.Realization
