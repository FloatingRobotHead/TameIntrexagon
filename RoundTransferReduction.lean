module

public import RoundTransferCongruence
public import CommonLoop
public import JointIntrexagon

@[expose] public section

/-!
# Applying the transfer criterion to tame diagrams

Only one auxiliary unknotted loop is needed. It may be disjoint from the
knot, and no prescribed agreement is required away from it.
-/
namespace Tame
open Filter Topology Set Ray.Box

/-- A polygonal chart that agrees on one auxiliary unknot with a
homeomorphism having constant increments on the integer lattice. -/
def PeriodicLoopChart (K : Knot) : Prop :=
  ∃ (n : ℕ) (v : Fin (n+3) → Space) (H G : Space ≃ₜ Space) (S : Set Space),
    Function.Injective (polygonMap v) ∧ H '' range K.curve = range (polygonMap v) ∧
      IsUnknot S ∧ H '' S = G '' S ∧ ConstantIncrements G

variable {K : Knot}

theorem PeriodicLoopChart.uniform_hits (h : PeriodicLoopChart K)
    (ne : ¬ IsUnknot (range K.curve)) : UniformManyHits K := by
  obtain ⟨n,v,H,G,S,inj,im,un,agreement,p⟩ := h
  have he : PreservesRound H := PreservesRound.of_common_loop un
    (agreement.symm ▸ p.preserves.push un)
  by_contra miss
  exact ne (he.pullback (polygon_unknot_of_no_uniform WeakSakuma.winding_one_pl miss v H inj im))

theorem ResidualTransfer.no_periodic_loop (ex : ResidualTransfer K) :
    ¬ PeriodicLoopChart K := fun h => ex.2.1 (h.uniform_hits ex.1.2.1)

/-- Agreement on a neighborhood with a map asymptotic to an invertible
linear transformation at infinity. -/
def SublinearGerm (H : Space ≃ₜ Space) : Prop :=
  ∃ (G : Space ≃ₜ Space) (a : Space) (A : Space ≃L[ℝ] Space),
    H =ᶠ[𝓝 a] G ∧ SublinearDrift (G.trans A.toHomeomorph.symm)

theorem SublinearGerm.preserves {H : Space ≃ₜ Space} (h : SublinearGerm H) :
    PreservesRound H := by
  obtain ⟨G,a,A,eq,d⟩ := h
  exact PreservesRound.of_germ (PreservesRound.of_sublinear A d) eq

theorem SublinearGerm.of_constant_increments {H G : Space ≃ₜ Space} {a : Space}
    (eq : H =ᶠ[𝓝 a] G) (p : ConstantIncrements G) : SublinearGerm H := by
  obtain ⟨A,h⟩ := p.lattice
  obtain ⟨B,hB⟩ := h.bounded G.continuous
  exact ⟨G,a,A,eq,SublinearDrift.of_bounded (B := B) hB⟩

def AperiodicTransfer (K : Knot) : Prop :=
  ResidualTransfer K ∧ ¬ PeriodicLoopChart K ∧
    ∀ H : Space ≃ₜ Space, IsUnknot (H '' range K.curve) → ¬ SublinearGerm H

theorem ResidualTransfer.aperiodic (ex : ResidualTransfer K) : AperiodicTransfer K :=
  ⟨ex,ex.no_periodic_loop,fun _ u g => ex.1.2.1 (g.preserves.pullback u)⟩

end Tame
