module

public import Tame.Stability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! Ambient motion of a pair of graphs in parallel planes. -/
namespace Tame.PairArc
open Set
noncomputable section

abbrev E := ℝ × ℂ

def Motion (S T : Set E) : Prop :=
  ∃ H : Time → E ≃ₜ E,
    Continuous (fun z : Time × E => H z.1 z.2) ∧
    Continuous (fun z : Time × E => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' S = T

def curve (f g : ℝ → ℂ) :=
  {z : E | z.1 ∈ Icc (-1:ℝ) 1 ∧ (z.2 = f z.1 ∨ z.2 = g z.1)}

theorem Motion.trans {S T U : Set E} (h : Motion S T) (k : Motion T U) : Motion S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x
    exact (congrArg _ (h₀ x)).trans (g₀ x)
  change ((G 1) ∘ (F 1)) '' S = U
  rw [image_comp,h₁,g₁]

end
end Tame.PairArc
