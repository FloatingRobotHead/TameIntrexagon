module

public import ShapeAdjustedSeries
public import StrongPatchDef
public import ConeSeries

@[expose] public section

/-! A controlled family of the original tests, with the stronger
annulus conclusion retained for each finite chart system. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section
def FixedCharts {K : Knot} (T : ℕ → PairLevel) (R : ℕ → ConeTest K) : Prop :=
  ∀ s : Finset ℕ, ∃ (D : ConeTest K) (f : Schedule D.τ) (lo H : ℝ) (r : ℕ → ℕ),
    (∀ n, D.η = (R n).η) ∧ r 0 = 0 ∧ (∀ n ∈ s, r n = n) ∧
    (∀ n, T (r n) ∈ levelsIn lo H) ∧
    (∀ n, Nonempty (ConeTest.Chart (D.vary f (T (r n))) (R (r n)))) ∧
    (∀ n, (R (r n)).B ⊆ (D.vary f (T (r n))).B) ∧
    TestEquations K D.hw D.hs lo H (fun l => (D.vary f l).S) D.C ∧
    GridControl K D.hw D.hs (T ∘ r) D.C ∧
    (∀ z ∈ (D.vary f (T (r 0))).S, Selected K D.hw D.hs z.1) ∧
    ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.Moves f G ∧ D.AdjustedMoves f G


theorem FixedCharts.ordinary {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}
    (h : FixedCharts T R) : CommonCharts T R := by
  intro s
  obtain ⟨D,f,lo,H,r,_,start,fix,levels,charts,sub,equations,ctrl,sel,moves⟩ := h s
  exact ⟨D,f,lo,H,r,start,fix,levels,charts,sub,equations,ctrl,sel,
    fun G cg cg' => (moves G cg cg').1⟩


end
end Tame.Ray.Box
