module

public import ConeChart

@[expose] public section

/-! A model choice that may vary with the prescribed levels. -/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section

structure Shape where
  p : ℝ
  μ : ℝ
  κ : Time

def Shape.Safe (q : Shape) (a : ℝ) : Prop :=
  q.p ∈ Ioo 0 a ∧ q.p < 1/2 ∧ 0 < q.μ ∧ 2*q.μ < q.p ∧ q.κ.val ∈ Ioo 0 a ∧ q.κ.val < 1/2

structure Schedule (τ : ℝ) where
  q : PairLevel → Shape
  E : PairLevel → Errors τ
  cp : Continuous (fun l => (q l).p)
  cm : Continuous (fun l => (q l).μ)
  ck : Continuous (fun l => (q l).κ)
  cont : ∀ i, Continuous (fun z : PairLevel × FrameBase τ × ℝ => E z.1 i z.2.1 z.2.2)
  seam : ∀ l i d u, E l i (topEdge d,u) = E l i (bottom d,u)

theorem Schedule.ce {τ : ℝ} (f : Schedule τ) (l : PairLevel) (i : Bool) :
    Continuous (f.E l i).uncurry := (f.cont i).comp (continuous_const.prodMk continuous_id)

namespace ConeTest
variable {K : Knot} (D : ConeTest K)

def vary (f : Schedule D.τ) (l : PairLevel) : ConeTest K :=
  {D with level := l, p := (f.q l).p, μ := (f.q l).μ, κ := (f.q l).κ, E := f.E l, ce := f.ce l}

def sweep (f : Schedule D.τ) (L : Time → PairLevel) : Set StageFrame :=
  {q | q.2 ∈ (D.vary f (L q.1)).B}
def Moves (f : Schedule D.τ) (L : Time → PairLevel) : Prop :=
  ∀ (G : PathField), (∀ i, Continuous (G i)) →
  ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
    ∃ (u : Time) (z : TestPoint D.τ),
      z ∈ (D.vary f (L u)).shifted (slice G u) ε ∧ Q (u,vertices K D.w z.1) = 0

def LimitMoves (f : Schedule D.τ) (L : Time → PairLevel) : Prop :=
  ∀ (G : PathField), (∀ i, Continuous (G i)) →
  ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ (e : ℕ → ℝ) (u : ℕ → Time) (z : ℕ → TestPoint D.τ)
        (b : Time) (x : (D.vary f (L b)).S),
      (∀ j, 0 < e j) ∧ Tendsto e atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 b) ∧
      Tendsto z atTop (𝓝 x.val) ∧
      ∀ j, z j ∈ (D.vary f (L (u j))).shifted (slice G (u j)) (e j) ∧
        Q (u j,vertices K D.w (z j).1) = 0
end ConeTest
end
end Tame.Ray.Box
