module

public import ArcMoving
public import MarkerRatio

@[expose] public section

/-! A vanishing marker bound controls the ratio as the secant moves.
Only the sign at S must be specified. The equations determine the
signs at R and T, with no uniform lower bound on the distance of S. -/
namespace Tame
open Set Filter Topology

theorem Triangle.Narrow.ratio_zero {U R S T V : ℕ → Space}
    {X : ℕ → Space →ₗ[ℝ] ℝ} {B : ℕ → ℝ}
    (narrow : ∀ i, Triangle.Narrow (U i) (T i) (S i) (R i) (V i) (B i))
    (small : Tendsto B atTop (𝓝 0))
    (vanish : ∀ᶠ i in atTop, X i (V i - U i) = 0)
    (off : ∀ᶠ i in atTop, X i (S i - U i) ≠ 0) :
    Tendsto (fun i => |X i (T i - U i)| / |X i (S i - U i)|) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  filter_upwards [vanish,off] with i hi ho
  exact ((narrow i).bound hi ho).le

namespace Arc

theorem moving_narrow {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ v₀ : ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (ct : Tendsto t atTop (𝓝 t₀)) (cv : Tendsto v atTop (𝓝 v₀))
    (fv : F₀ (K.curve v₀ - K.curve u) = 1) (xv : X₀ (K.curve v₀ - K.curve u) = 0)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u))
    (ends : ∀ i, Ends K H d w u (v i))
    (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    {B : ℕ → ℝ} (small : Tendsto B atTop (𝓝 0))
    (narrow : ∀ i, Triangle.Narrow (K.curve u) (K.curve (t i)) (K.curve (s i))
      (K.curve (r i)) (K.curve (v i)) (B i)) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    (∀ᶠ i in atTop, X i (K.curve (s i)-K.curve u) < 0) → HasTrefoilHexagon K := by
  intro F X neg
  have axes : ∀ᶠ i in atTop, X i (K.curve (v i)-K.curve u) = 0 :=
    (moving_axes (K := K) (u := u) cv fv xv).2.2.mono fun _ h => h.2
  refine moving_asymptotic (K := K) (H := H) (d := d) (w := w) (u := u)
    cr cs ct cv fv xv ht ok ?_ ?_
  · filter_upwards [axes,neg] with i hi hs
    obtain ⟨mk,_⟩ := narrow i
    obtain ⟨eg,eq⟩ := mk.transverse (X := (X i).toLinearMap) hi
    have pos : 0 < X i (K.curve (r i)-K.curve u) :=
      pos_of_mul_pos_right (eg.symm ▸ neg_pos.mpr (mul_neg_of_pos_of_neg mk.hw hs)) mk.hz.le
    exact ⟨ends i,ord i,pos,hs,(mul_pos mk.hl pos).trans_eq eq.symm⟩
  exact Triangle.Narrow.ratio_zero (U := fun _ => K.curve u)
    (S := fun i => K.curve (s i)) (R := fun i => K.curve (r i))
    (T := fun i => K.curve (t i)) (V := fun i => K.curve (v i))
    (X := fun i => (X i).toLinearMap) narrow small axes (neg.mono fun _ h => h.ne)

/-- No coherent choice of side is needed along the moving secants.
If S is positive infinitely often, reverse the transverse coordinate
on that subsequence. Its zero set and all station comparisons persist. -/
theorem moving_unsigned {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ v₀ : ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (ct : Tendsto t atTop (𝓝 t₀)) (cv : Tendsto v atTop (𝓝 v₀))
    (fv : F₀ (K.curve v₀ - K.curve u) = 1) (xv : X₀ (K.curve v₀ - K.curve u) = 0)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u))
    (ends : ∀ i, Ends K H d w u (v i))
    (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    {B : ℕ → ℝ} (small : Tendsto B atTop (𝓝 0))
    (narrow : ∀ i, Triangle.Narrow (K.curve u) (K.curve (t i)) (K.curve (s i))
      (K.curve (r i)) (K.curve (v i)) (B i)) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    (∀ᶠ i in atTop, X i (K.curve (s i)-K.curve u) ≠ 0) → HasTrefoilHexagon K := by
  intro F X nonzero
  by_cases neg : ∀ᶠ i in atTop, X i (K.curve (s i)-K.curve u) < 0
  · exact moving_narrow cr cs ct cv fv xv ht ok ends ord small narrow neg
  have many : ∃ᶠ i in atTop, 0 < X i (K.curve (s i)-K.curve u) :=
    ((not_eventually.mp neg).and_eventually nonzero).mono fun _ h =>
      (le_of_not_gt h.1).lt_of_ne h.2.symm
  obtain ⟨φ,mono,pos⟩ := extraction_of_frequently_atTop many
  have co := mono.tendsto_atTop
  have xv' : (-X₀) (K.curve v₀ - K.curve u) = 0 := by
    rw [ContinuousLinearMap.neg_apply,xv,neg_zero]
  refine moving_narrow (K := K) (u := u) (X₀ := -X₀)
    (cr.comp co) (cs.comp co) (ct.comp co) (cv.comp co) fv xv' ht ?_
    (fun i => ends (φ i)) (fun i => ord (φ i)) (small.comp co) (fun i => narrow (φ i)) ?_
  · intro z hz eq
    rw [ContinuousLinearMap.neg_apply,neg_eq_zero] at eq
    exact ok z hz eq
  refine Eventually.of_forall fun i => ?_
  have flip : -X₀ - (-X₀) (K.curve (v (φ i)) - K.curve u) • F (φ i) = -(X (φ i)) := by
    ext q
    change -X₀ q - (-(X₀ (K.curve (v (φ i)) - K.curve u))) * (F (φ i)) q =
      -(X₀ q - X₀ (K.curve (v (φ i)) - K.curve u) * (F (φ i)) q)
    ring
  change (-X₀ - (-X₀) (K.curve (v (φ i))-K.curve u) • F (φ i))
    (K.curve (s (φ i))-K.curve u) < 0
  rw [flip,ContinuousLinearMap.neg_apply]
  exact neg_neg_of_pos (pos i)

end Arc
end Tame
