module

public import FlatLimitGeometry
public import CollinearLine

@[expose] public section

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

structure FlatBracket (A : ScaleArray K L) (P : Space) (u : Fin 6 → ℝ)
    (w g ep en : ℝ) (l : LineParam) (D X : Space →ₗ[ℝ] ℝ) : Prop where
  good : through K l ∉ rationalLines K
  line : ∀ B ∈ A.P, X (B-P) = 0 → B ∈ through K l
  fixed : K.curve (u 5) = P
  axis : AxisContact K.curve D X P w g 0
  rear : ∀ f ∈ uIcc w g, K.curve f ∈ A.J
  pos : K.curve ep ∈ A.I ∧ 0 < X (K.curve ep-P)
  neg : K.curve en ∈ A.I ∧ X (K.curve en-P) < 0
  ax : X (K.curve (u 1)-P) = 0
  bx : X (K.curve (u 4)-P) = 0
  va : 0 < D (K.curve (u 1)-P)
  vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P)
  order : ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ∀ f ∈ uIcc w g,
    FiveOrder ![ep,q.1,f,q.2,u 5] ∧ FiveOrder ![en,q.1,f,q.2,u 5]

end
end Tame.Ray.Box.Mixed.Sweep
