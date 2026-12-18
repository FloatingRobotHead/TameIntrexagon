module

public import CoincidentSigns

@[expose] public section

/-!
# A neighborhood exclusion for actual displaced records

Use the observed heights themselves. The two strict inequalities on the
rows are homogeneous. No division by the size of the displacement and
no bound on a sequence of normalized coefficients are needed here.
-/
namespace Tame.Triangle
open Set Filter Topology

def OppositeRows (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (r : Fin 6 → ℝ) : Prop :=
  let y := fun i => H (K.curve (r i)) - d
  ∃ f : Fin 6 → ℝ × ℝ, Model.Sectors f ∧
    Model.row (fun i => (f i).2) y < 0 ∧
    Model.row (fun i => (f i).2) y < Model.row (fun i => (f i).1) y

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {τ : Fin 6 → ℝ}

theorem displaced_signs
    (flat : ∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → ∀ᶠ x in 𝓝 (τ i), H (K.curve x) = d)
    (side : ∀ᶠ x in 𝓝 (τ 3), d ≤ H (K.curve x))
    (hits : ∃ᶠ r in 𝓝 τ, OppositeRows K H d r) :
    (∃ᶠ x in 𝓝 (τ 1), d < H (K.curve x)) ∧ (∃ᶠ x in 𝓝 (τ 0), H (K.curve x) < d) := by
  have ev (i : Fin 6) : Tendsto (fun r : Fin 6 → ℝ => r i) (𝓝 τ) (𝓝 (τ i)) :=
    (continuous_apply i).tendsto τ
  have good : ∀ᶠ r in 𝓝 τ, OppositeRows K H d r →
      d < H (K.curve (r 1)) ∧ H (K.curve (r 0)) < d := by
    filter_upwards [(ev 2).eventually (flat 2 (by decide)),
      (ev 4).eventually (flat 4 (by decide)), (ev 5).eventually (flat 5 (by decide)),
      (ev 3).eventually side] with r z a t w pass
    obtain ⟨f,sec,blue,gap⟩ := pass
    have sg := sec.coincident (h := fun i => H (K.curve (r i)) - d)
      (sub_eq_zero.mpr z) (sub_eq_zero.mpr a) (sub_eq_zero.mpr t)
      (sub_nonneg.mpr w) blue gap
    exact ⟨sub_pos.mp sg.1,sub_neg.mp sg.2⟩
  have both := (hits.and_eventually good).mono (fun _ h => h.2 h.1)
  exact ⟨(ev 1).frequently (both.mono fun _ h => h.1),
    (ev 0).frequently (both.mono fun _ h => h.2)⟩

theorem ArmRestriction.local_exclusion {M : Space} {p : Fin 5 → ℝ} {m : ℝ}
    (res : ArmRestriction K) (order : FiveOrder p)
    (ap : Approximable K H d M p 0 1)
    (u : p 0 = τ 1) (v : p 1 = τ 0)
    (pu : H (K.curve (τ 1)) = d) (pv : H (K.curve (τ 0)) = d)
    (flat : ∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → ∀ᶠ x in 𝓝 (τ i), H (K.curve x) = d)
    (side : ∀ᶠ x in 𝓝 (τ 3), d ≤ H (K.curve x))
    (loc : m ∈ uIoo (p 1) (p 2)) (above : d < H (K.curve m)) :
    ∀ᶠ r in 𝓝 τ, ¬ OppositeRows K H d r := by
  by_contra close
  have signs := displaced_signs flat side close
  rw [← u, ← v] at signs
  exact above.not_ge (res.near order ap (s := fun _ => p) tendsto_const_nhds
    (Eventually.of_forall fun _ => by simp only [u,pu])
    (Eventually.of_forall fun _ => by simp only [v,pv])
    (Frequently.of_forall fun _ => signs) m loc)

/-- A positive / negative displacement works no matter how small its
magnitude. There need not be a limiting matrix of directions. -/
theorem displaced_trefoil {M : Space} {p : Fin 5 → ℝ} {m : ℝ}
    (order : FiveOrder p) (ap : Approximable K H d M p 0 1)
    (u : p 0 = τ 1) (v : p 1 = τ 0)
    (pu : H (K.curve (τ 1)) = d) (pv : H (K.curve (τ 0)) = d)
    (flat : ∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → ∀ᶠ x in 𝓝 (τ i), H (K.curve x) = d)
    (side : ∀ᶠ x in 𝓝 (τ 3), d ≤ H (K.curve x))
    (loc : m ∈ uIoo (p 1) (p 2)) (above : d < H (K.curve m))
    (hits : ∃ᶠ r in 𝓝 τ, OppositeRows K H d r) : HasTrefoilHexagon K := by
  by_contra no
  exact hits ((arm_restriction no).local_exclusion order ap u v pu pv flat side loc above)

end Tame.Triangle
