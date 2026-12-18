module

public import Shape
public import JointGrid
public import UniversalCone

@[expose] public section

/-! Data needed for continuation between different positive scales. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section

structure Marked {K : Knot} (D : ConeTest K) : Prop where
  reg : D.Regular
  one : ∀ z ∈ D.S, CollinearFrame K D.hw D.hs z.1 → AtMostOne K (vertices K D.w z.1)
  ahead : ∀ z ∈ D.S, AheadHits K z.1 z.2.1 z.2.2.1
  bc : ∀ i x, D.C i x ∈ Icc (3/4 : ℝ) (5/4)

def CommonCharts {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop :=
  ∀ s : Finset ℕ, ∃ (D : ConeTest K) (f : Schedule D.τ) (lo H : ℝ) (r : ℕ → ℕ),
    r 0 = 0 ∧ (∀ n ∈ s, r n = n) ∧
    (∀ n, T (r n) ∈ levelsIn lo H) ∧
    (∀ n, Nonempty (ConeTest.Chart (D.vary f (T (r n))) (R (r n)))) ∧
    (∀ n, (R (r n)).B ⊆ (D.vary f (T (r n))).B) ∧
    TestEquations K D.hw D.hs lo H (fun l => (D.vary f l).S) D.C ∧
    GridControl K D.hw D.hs (T ∘ r) D.C ∧
    (∀ z ∈ (D.vary f (T (r 0))).S, Selected K D.hw D.hs z.1) ∧
    ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.Moves f G

structure Series {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop where
  marked : ∀ n, Marked (R n)
  levels : ∀ n, (R n).level = T n
  charts : CommonCharts T R
  common : ∀ n, (R n).τ = (R 0).τ ∧ (R n).σ = (R 0).σ ∧ (R n).ρ = (R 0).ρ ∧
    (R n).c = (R 0).c ∧ (R n).η = (R 0).η
  pos : (R 0).τ < 1/4 ∧ 0 < (R 0).σ ∧ 0 < (R 0).ρ ∧ 0 < (R 0).p ∧
    0 < (R 0).μ ∧ (R 0).κ.val ∈ Ioo (0:ℝ) (1/2)

end
end Tame.Ray.Box
