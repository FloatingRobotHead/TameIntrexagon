module

public import ConeResponse

@[expose] public section

/-! A path of levels and physical fields that can vary with its time. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

def atLevel (l : PairLevel) : ConeTest K := {D with level := l}
def frames (L : Time → PairLevel) : Set StageFrame :=
  {q | q.2 ∈ (D.atLevel (L q.1)).B}
abbrev PathField := Bool → StageFrame × ℝ → Space
def slice (G : PathField) (u : Time) : Field := fun i y => G i ((u,y.1),y.2)
def Crosses (L : Time → PairLevel) : Prop :=
  ∀ (G : PathField), (∀ i, Continuous (G i)) →
  ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
    ∃ (u : Time) (z : TestPoint D.τ),
      z ∈ (D.atLevel (L u)).shifted (slice G u) ε ∧ Q (u,vertices K D.w z.1) = 0

def PathResponse (L : Time → PairLevel) : Prop :=
  ∀ (G : PathField), (∀ i, Continuous (G i)) →
  ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ (e : ℕ → ℝ) (u : ℕ → Time) (z : ℕ → TestPoint D.τ)
        (b : Time) (x : (D.atLevel (L b)).S),
      (∀ j, 0 < e j) ∧ Tendsto e atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 b) ∧
      Tendsto z atTop (𝓝 x.val) ∧
      ∀ j, z j ∈ (D.atLevel (L (u j))).shifted (slice G (u j)) (e j) ∧
        Q (u j,vertices K D.w (z j).1) = 0

end
end Tame.Ray.Box.ConeTest
