module

public import RoundTransferLattice

@[expose] public section

/-!
# Recovering the linear part of a lift from lattice congruence

The lift need only preserve congruence in the forward direction.
Continuity supplies the deck action. Properness prevents a singular
real-linear part, even when the target translations are unspecified.
-/
namespace Tame
open Filter Topology Set
noncomputable section

def RespectsCongruence (F : Space → Space) : Prop :=
  ∀ (x : Space) (z : Fin 3 → ℤ), ∃ w : Fin 3 → ℤ,
    F (x + integerVector z) = F x + integerVector w

def ConstantIncrements (F : Space → Space) : Prop :=
  ∀ (x : Space) (z : Fin 3 → ℤ),
    F (x + integerVector z) - F x = F (integerVector z) - F 0

namespace RespectsCongruence

private theorem int_constant (f : Space → ℝ) (c : Continuous f)
    (h : ∀ x : Space, ∃ n : ℤ, f x = n) (x y : Space) : f x ≤ f y := by
  by_contra! lt
  obtain ⟨m,hm⟩ := h y
  obtain ⟨n,hn⟩ := h x
  rw [hm,hn] at lt
  have s : (m:ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_of_lt (Int.cast_lt.mp lt))
  obtain ⟨z,hz⟩ := intermediate_value_univ y x c
    (show (m:ℝ) + 1/2 ∈ Icc (f y) (f x) from ⟨by linarith,by linarith⟩)
  obtain ⟨k,hk⟩ := h z
  have lo : m < k := Int.cast_lt (R := ℝ) |>.mp (by linarith)
  have hi : (k:ℝ) < ((m+1:ℤ):ℝ) := by push_cast; linarith
  exact (Int.cast_lt.mp hi).not_ge (Int.add_one_le_of_lt lo)

variable {F : Space ≃ₜ Space}

theorem constant (p : RespectsCongruence F) : ConstantIncrements F := by
  intro x z
  ext i
  let f (y : Space) := (F (y + integerVector z) - F y) i
  have c : Continuous f :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous)
  have h : ∀ y : Space, ∃ n : ℤ, f y = n := by
    intro y
    obtain ⟨w,hw⟩ := p y z
    refine ⟨w i,?_⟩
    unfold f
    rw [hw,add_sub_cancel_left]
    rfl
  simpa only [f,zero_add] using le_antisymm (int_constant f c h x 0) (int_constant f c h 0 x)

end RespectsCongruence

namespace ConstantIncrements

variable {F : Space ≃ₜ Space}

private def action (p : ConstantIncrements F) : (Fin 3 → ℤ) →+ Space where
  toFun := fun z => F (integerVector z) - F 0
  map_zero' := by
    have e : integerVector 0 = 0 := by ext i; exact Int.cast_zero
    rw [e,sub_self]
  map_add' := by
    intro z w
    have e : integerVector (z+w) = integerVector z + integerVector w := by
      ext i; exact Int.cast_add (z i) (w i)
    rw [e,←p (integerVector z) w]
    abel

private def linearPart (p : ConstantIncrements F) : Space →L[ℝ] Space :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (p.action (Pi.single i 1))

private theorem linearPart_integer (p : ConstantIncrements F) (z : Fin 3 → ℤ) :
    p.linearPart (integerVector z) = F (integerVector z) - F 0 := by
  rw [linearPart,ContinuousLinearMap.sum_apply]
  change (∑ i, (z i:ℝ) • p.action (Pi.single i 1)) = p.action z
  simp_rw [Int.cast_smul_eq_zsmul,←map_zsmul,←Pi.single_smul]
  rw [← map_sum,Finset.univ_sum_single]
  simp

private theorem linearPart_inj (p : ConstantIncrements F) :
    Function.Injective p.linearPart.toLinearMap := by
  have b := bounded_of_integer_periods (F.continuous.sub p.linearPart.continuous)
  obtain ⟨B,hB⟩ := b (by
    intro x z
    change F (x + integerVector z) - p.linearPart (x + integerVector z) = F x - p.linearPart x
    rw [map_add p.linearPart,linearPart_integer,←p x z]
    abel)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space) B).exists_bound_of_continuousOn
    F.symm.continuous.continuousOn
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change p.linearPart x = 0 at hx
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  let t := (|C|+1)/‖x‖
  have ht : 0 < t := by unfold t; positivity
  have le : F (t • x) ∈ Metric.closedBall (0 : Space) B := by
    have d := hB (t • x)
    change ‖F (t • x) - p.linearPart (t • x)‖ ≤ B at d
    simpa only [Metric.mem_closedBall,dist_zero_right,map_smul,hx,smul_zero,sub_zero] using d
  have bound := hC _ le
  rw [F.symm_apply_apply,norm_smul,Real.norm_of_nonneg ht.le,
    show t * ‖x‖ = |C| + 1 from div_mul_cancel₀ _ pos.ne'] at bound
  linarith [le_abs_self C]

theorem lattice (p : ConstantIncrements F) : ∃ A : Space ≃L[ℝ] Space, LatticeLift F A := by
  let A := LinearEquiv.ofBijective p.linearPart.toLinearMap
    ⟨p.linearPart_inj,LinearMap.injective_iff_surjective.mp p.linearPart_inj⟩
  refine ⟨A.toContinuousLinearEquiv,fun x z => ?_⟩
  change F (x + integerVector z) = F x + p.linearPart (integerVector z)
  rw [linearPart_integer,←p x z,add_sub_cancel]

theorem preserves (p : ConstantIncrements F) : PreservesRound F := by
  obtain ⟨A,h⟩ := p.lattice
  exact h.preserves

end ConstantIncrements

theorem RespectsCongruence.preserves {F : Space ≃ₜ Space} (p : RespectsCongruence F) :
    PreservesRound F :=
  p.constant.preserves

/-- The pending extension statement is entirely local on the original map.
No condition on the knot is involved. -/
def PeriodicGermExtension : Prop :=
  ∀ H : Space ≃ₜ Space, ∃ (G : Space ≃ₜ Space) (a : Space),
    H =ᶠ[𝓝 a] G ∧ ConstantIncrements G

theorem PeriodicGermExtension.preserves (h : PeriodicGermExtension) (H : Space ≃ₜ Space) :
    PreservesRound H := by
  obtain ⟨G,a,eq,p⟩ := h H
  exact PreservesRound.of_germ p.preserves eq

theorem PeriodicGermExtension.no_transfer (h : PeriodicGermExtension) (K : Knot) :
    ¬ TransferException K := by
  intro ex
  obtain ⟨H,e⟩ := ex.1
  apply ex.2.1
  apply (h.preserves H).pullback
  rw [e]
  exact AmbientIsotopic.refl _

end
end Tame
