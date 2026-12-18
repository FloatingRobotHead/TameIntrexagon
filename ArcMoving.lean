module

public import ArcAsymptotic

@[expose] public section

/-!
# Normalizing the moving secants from two fixed coordinates

If V varies, the station functional is rescaled to give it value one.
A shear then makes the transverse functional vanish at V. Both changes
tend to the identity in the given normalization at the limiting point.
-/
namespace Tame.Arc
open Set Filter Topology

theorem moving_axes {K : Knot} {u v₀ : ℝ} {v : ℕ → ℝ} {F₀ X₀ : Space →L[ℝ] ℝ}
    (cv : Tendsto v atTop (𝓝 v₀)) (fv : F₀ (K.curve v₀ - K.curve u) = 1)
    (xv : X₀ (K.curve v₀ - K.curve u) = 0) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    Tendsto F atTop (𝓝 F₀) ∧ Tendsto X atTop (𝓝 X₀) ∧
      ∀ᶠ i in atTop, F i (K.curve (v i)-K.curve u) = 1 ∧ X i (K.curve (v i)-K.curve u) = 0 := by
  intro F X
  let P := fun i => K.curve (v i) - K.curve u
  have cp : Tendsto P atTop (𝓝 (K.curve v₀ - K.curve u)) :=
    ((K.continuous.tendsto _).comp cv).sub_const _
  have f : Tendsto (fun i => F₀ (P i)) atTop (𝓝 1) := by
    rw [← fv]
    exact (F₀.continuous.tendsto _).comp cp
  have x : Tendsto (fun i => X₀ (P i)) atTop (𝓝 0) := by
    rw [← xv]
    exact (X₀.continuous.tendsto _).comp cp
  have cF : Tendsto F atTop (𝓝 F₀) := by
    have k : Tendsto (fun _ : ℕ => F₀) atTop (𝓝 F₀) := tendsto_const_nhds
    simpa only [inv_one,one_smul] using (f.inv₀ one_ne_zero).smul k
  have cX : Tendsto X atTop (𝓝 X₀) := by
    have k : Tendsto (fun _ : ℕ => X₀) atTop (𝓝 X₀) := tendsto_const_nhds
    simpa only [zero_smul,sub_zero] using k.sub (x.smul cF)
  refine ⟨cF,cX,?_⟩
  filter_upwards [f.eventually_ne one_ne_zero] with i hi
  have f1 : F i (P i) = 1 := inv_mul_cancel₀ hi
  change F i (P i) = 1 ∧ X₀ (P i) - X₀ (P i) * F i (P i) = 0
  simp only [f1,mul_one,sub_self,and_self]

/-- It suffices to verify the position and sign conditions on a tail.
The moving axes and their convergence follow from the fixed limiting
coordinates, including when the projection of the chord ST collapses. -/
theorem moving_asymptotic {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ v₀ : ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (ct : Tendsto t atTop (𝓝 t₀)) (cv : Tendsto v atTop (𝓝 v₀))
    (fv : F₀ (K.curve v₀ - K.curve u) = 1) (xv : X₀ (K.curve v₀ - K.curve u) = 0)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u)) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    (∀ᶠ i in atTop, Ends K H d w u (v i) ∧ Across w (r i) (s i) (t i) u (v i) ∧
      0 < X i (K.curve (r i)-K.curve u) ∧ X i (K.curve (s i)-K.curve u) < 0 ∧
      0 < X i (K.curve (t i)-K.curve u)) →
    Tendsto (fun i => |X i (K.curve (t i)-K.curve u)| /
      |X i (K.curve (s i)-K.curve u)|) atTop (𝓝 0) →
    HasTrefoilHexagon K := by
  intro F X ev ratio
  obtain ⟨cF,cX,axes⟩ := moving_axes (K := K) (u := u) cv fv xv
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ev.and axes)
  have all (i : ℕ) := hk (i+k) (Nat.le_add_left k i)
  have co := tendsto_add_atTop_nat k
  exact asymptotic (K := K) (u := u) (v := fun i => v (i+k))
    (cr.comp co) (cs.comp co) (ct.comp co) (cX.comp co) (cF.comp co)
    (fun i => (all i).1.1) (fun i => (all i).1.2.1)
    (fun i => (all i).2.1) (fun i => (all i).2.2)
    (fun i => (all i).1.2.2.1) (fun i => (all i).1.2.2.2.1)
    (fun i => (all i).1.2.2.2.2) (ratio.comp co) ht ok

end Tame.Arc
