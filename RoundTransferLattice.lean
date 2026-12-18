module

public import RoundTransferInfinity
public import IntervalReduction

@[expose] public section

/-!
# A local criterion for homeomorphism transfer

Agreement with a single lift of a torus map on an arbitrarily small open
set is enough. No smoothness or regularity on the knot is required.
-/
namespace Tame
open Filter Topology Set
noncomputable section

namespace PreservesRound

variable {H G : Space ≃ₜ Space}

theorem of_germ {a : Space} (good : PreservesRound G) (eq : H =ᶠ[𝓝 a] G) :
    PreservesRound H := by
  have fixed : PreservesRound (H.trans G.symm) := by
    apply fixed_patch _ a
    filter_upwards [eq] with x hx
    change G.symm (H x) = x
    rw [hx,G.symm_apply_apply]
  have h := fixed.comp good
  have e : (H.trans G.symm).trans G = H := by ext x; simp [Homeomorph.trans_apply]
  rwa [e] at h

theorem of_sublinear (A : Space ≃L[ℝ] Space)
    (h : SublinearDrift (H.trans A.toHomeomorph.symm)) : PreservesRound H := by
  have p := h.preserves.comp (linear A)
  have e : (H.trans A.toHomeomorph.symm).trans A.toHomeomorph = H := by
    ext x
    simp [Homeomorph.trans_apply]
  rwa [e] at p

end PreservesRound

def integerVector (z : Fin 3 → ℤ) : Space := WithLp.toLp 2 fun i => (z i : ℝ)

/-- Equivariance with respect to the standard lattice, allowing a
linear change of basis in the target. -/
def LatticeLift (F : Space → Space) (A : Space ≃L[ℝ] Space) : Prop :=
  ∀ (x : Space) (z : Fin 3 → ℤ), F (x + integerVector z) = F x + A (integerVector z)

theorem bounded_of_integer_periods {F : Space → Space} (cf : Continuous F)
    (h : ∀ (x : Space) (z : Fin 3 → ℤ), F (x + integerVector z) = F x) :
    ∃ B : ℝ, ∀ x : Space, ‖F x‖ ≤ B := by
  let cube (r : Fin 3 → Time) : Space := WithLp.toLp 2 fun i => (r i).val
  have c : Continuous cube := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    exact (continuous_apply i).subtype_val
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (cf.comp c).continuousOn
  refine ⟨B,fun x => ?_⟩
  let r (i : Fin 3) : Time := ⟨Int.fract (x i),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  let z (i : Fin 3) := ⌊x i⌋
  have e : cube r + integerVector z = x := by
    ext i
    exact Int.fract_add_floor (x i)
  rw [←e,h]
  exact hB r (mem_univ r)

theorem LatticeLift.bounded {F : Space → Space} {A : Space ≃L[ℝ] Space}
    (h : LatticeLift F A) (cf : Continuous F) :
    ∃ B : ℝ, ∀ x : Space, ‖A.symm (F x) - x‖ ≤ B := by
  apply bounded_of_integer_periods ((A.symm.continuous.comp cf).sub continuous_id)
  intro x z
  change A.symm (F (x + integerVector z)) - (x + integerVector z) = A.symm (F x) - x
  rw [h,map_add,A.symm_apply_apply,add_sub_add_right_eq_sub]

theorem LatticeLift.preserves {G : Space ≃ₜ Space} {A : Space ≃L[ℝ] Space}
    (h : LatticeLift G A) : PreservesRound G := by
  obtain ⟨B,hB⟩ := h.bounded G.continuous
  exact PreservesRound.of_sublinear A (SublinearDrift.of_bounded (B := B) hB)

theorem TransferException.no_lattice_germ {K : Knot} (ex : TransferException K)
    {H G : Space ≃ₜ Space} (u : IsUnknot (H '' range K.curve))
    {a : Space} (eq : H =ᶠ[𝓝 a] G) {A : Space ≃L[ℝ] Space} (l : LatticeLift G A) :
    False :=
  ex.2.1 ((PreservesRound.of_germ l.preserves eq).pullback u)

end
end Tame
