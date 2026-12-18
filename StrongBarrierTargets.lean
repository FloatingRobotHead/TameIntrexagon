module

public import StrongBarrierJoint
public import StrongBarrier

@[expose] public section

/-! The same compact component meets the ordinary targets and the
complement of a barrier on the designated slice. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

theorem barrier_targets {G : Time → PairLevel} (cg : Continuous G)
    (resp : D.AdjustedMoves f G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular) (A : ∀ n, (R n).Planes)
    (t : ℕ → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.vary f (G (t n))) (R n)))
    {t₀ : Time} {Z : Set FourPoints} (h₀ : t₀.val ∈ Ioo (0:ℝ) 1)
    (bar : Barrier D f G t₀ Z)
    (closed : IsClosed ((D.vary f (G t₀)).B \ Z))
    (safe : ∀ C ⊆ D.sweep f G, IsConnected C →
      (C ∩ ({t₀} ×ˢ Z : Set StageFrame)).Nonempty →
      Disjoint C ({t₀} ×ˢ ((D.vary f (G t₀)).B \ Z))) :
    ∃ V : Set StageFrame, IsCompact V ∧ IsConnected V ∧ V ⊆ D.sweep f G ∧
      (∀ n, ((Prod.snd '' V) ∩ (R n).winners (A n)).Nonempty) ∧
      ((Prod.snd '' V) ∩ ((D.vary f (G t₀)).B \ Z)).Nonempty := by
  exact D.barrier_core f cg R reg A t ht chart h₀
    (resp.barrier_response bar cg) bar.compact closed safe

end
end Tame.Ray.Box.ConeTest
