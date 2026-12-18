module

public import PentagonBounds
public import ArcAsymptotic

@[expose] public section

/-!
# Endpoint replacement with a controlled transverse error

For the far hit the model ratio is bounded by a constant times μ/α.
The same limit holds for the physical ratio with an extra error of
at most μ/α. Neither transverse distance needs a positive lower bound.
-/
namespace Tame.Arc
open Set Filter Topology

theorem ratio_collapse {p b d μ α xT xS : ℕ → ℝ} {B : ℝ}
    (params : ∀ i, 0 < α i ∧ α i ≤ 1-p i ∧ 1 < b i ∧ 1 < d i ∧ d i ≤ B ∧
      0 < μ i ∧ 2*μ i < α i)
    (small : Tendsto (fun i => μ i / α i) atTop (𝓝 0))
    (strict : ∀ i, |xT i| / |xS i| ≤
      (Model.ξ (μ i) (d i)+d i*Model.X (μ i) (b i))/(1-p i-Model.X (μ i) (b i)) + μ i/α i) :
    Tendsto (fun i => |xT i|/|xS i|) atTop (𝓝 0) := by
  have upper : Tendsto (fun i => 4*B*(μ i/α i) + μ i/α i) atTop (𝓝 0) := by
    simpa only [Pi.add_apply,mul_zero,zero_add] using (small.const_mul (4*B)).add small
  refine squeeze_zero (fun _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ upper
  intro i
  obtain ⟨ha,ap,hb,hd,db,hm,ma⟩ := params i
  have est := (Triangle.ratio_bound_free ha ap hb hd db hm ma).2.2
  exact (strict i).trans (add_le_add_left est _)

/-- In the far-hit branch the vanishing scale ratio makes the crossing
station converge. The limiting contact inequalities then suffice. -/
theorem far_model {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ : ℝ}
    {X F : ℕ → Space →L[ℝ] ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    {p b D μ α : ℕ → ℝ} {B : ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀)) (ct : Tendsto t atTop (𝓝 t₀))
    (cX : Tendsto X atTop (𝓝 X₀)) (cF : Tendsto F atTop (𝓝 F₀))
    (ends : ∀ i, Ends K H d w u (v i)) (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    (fv : ∀ i, F i (K.curve (v i)-K.curve u) = 1)
    (xv : ∀ i, X i (K.curve (v i)-K.curve u) = 0)
    (pr : ∀ i, 0 < X i (K.curve (r i)-K.curve u))
    (ns : ∀ i, X i (K.curve (s i)-K.curve u) < 0)
    (pt : ∀ i, 0 < X i (K.curve (t i)-K.curve u))
    (params : ∀ i, 0 < α i ∧ α i ≤ 1-p i ∧ 1 < b i ∧ 1 < D i ∧ D i ≤ B ∧
      0 < μ i ∧ 2*μ i < α i)
    (small : Tendsto (fun i => μ i / α i) atTop (𝓝 0))
    (strict : ∀ i, |X i (K.curve (t i)-K.curve u)| / |X i (K.curve (s i)-K.curve u)| ≤
      (Model.ξ (μ i) (D i)+D i*Model.X (μ i) (b i))/(1-p i-Model.X (μ i) (b i)) + μ i/α i)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u)) :
    HasTrefoilHexagon K :=
  asymptotic cr cs ct cX cF ends ord fv xv pr ns pt
    (ratio_collapse (xT := fun i => X i (K.curve (t i)-K.curve u))
      (xS := fun i => X i (K.curve (s i)-K.curve u)) params small strict) ht ok

end Tame.Arc
