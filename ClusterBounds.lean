module

public import PlanarReduction

@[expose] public section

/-!
# Closed arm bounds from both orientations of the marker test

If both sides of the plane occur arbitrarily close to Q, changing
the sign of the height moves the marker from the second part of the
arm to the first. This gives opposite inequalities on the two parts.
-/
namespace Tame.Triangle
open Set Filter Topology
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {p : Fin 5 → ℝ}
  (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
  (plane : ∀ i, H (K.curve (p i)) = d)
  (pent : ∀ M, H M ≠ d → StrictAt (K.curve ∘ p) M)
include no ord plane pent

private theorem closed_marker_bound {b : Bool}
    (hs : TestSigns b (fun x => H (K.curve x)) d p) :
    ∀ x ∈ uIcc (tipTime b p) (p 1), H (K.curve x) ≤ d := by
  have ne : tipTime b p ≠ p 1 := by
    have inj : Function.Injective p :=
      ord.elim (fun h => h.1.injective) (fun h => h.1.injective)
    cases b
    · exact inj.ne (by decide : (2 : Fin 5) ≠ 1)
    · exact inj.ne (by decide : (0 : Fin 5) ≠ 1)
  rw [← closure_uIoo ne]
  have closed : IsClosed {x | H (K.curve x) ≤ d} :=
    isClosed_le (H.continuous_of_finiteDimensional.comp K.continuous) continuous_const
  refine closure_minimal ?_ closed
  intro x hx
  change H (K.curve x) ≤ d
  apply le_of_not_gt
  intro pos
  have marked : Inserted b x p := by
    cases b
    · rw [uIoo_comm] at hx
      exact ord.marked hx
    · exact ord.before hx
  exact no ((pent _ pos.ne').trefoil marked plane pos hs)

theorem paired_arm_bound
    (pair : Paired (fun x => H (K.curve x)) d (p 0) (p 2) (p 3) (p 4)) :
    ∀ x ∈ uIcc (p 0) (p 2), H (K.curve x) ≤ d := by
  have before := closed_marker_bound no ord plane pent (b := true) (Or.inr pair)
  have after := closed_marker_bound no ord plane pent (b := false) (Or.inr pair)
  intro x hx
  rcases uIcc_subset_uIcc_union_uIcc (b := p 1) hx with h|h
  · exact before x h
  rw [uIcc_comm] at h
  exact after x h

theorem split_arm_bound
    (neg : ∃ᶠ x in 𝓝 (p 1), H (K.curve x) < d)
    (partner : Partner false (fun x => H (K.curve x)) d (p 0) (p 2) (p 3) (p 4)) :
    (∀ x ∈ uIcc (p 1) (p 2), H (K.curve x) ≤ d) ∧
      ((∀ᶠ x in 𝓝 (p 1), H (K.curve x) ≤ d) ∨
        ((∃ᶠ x in 𝓝 (p 1), d < H (K.curve x)) ∧
          ∀ x ∈ uIcc (p 0) (p 1), d ≤ H (K.curve x))) := by
  constructor
  · rw [uIcc_comm]
    exact closed_marker_bound no ord plane pent (b := false) (Or.inl ⟨neg,partner⟩)
  refine or_iff_not_imp_left.mpr fun bad => ?_
  have pos : ∃ᶠ x in 𝓝 (p 1), d < H (K.curve x) := by
    simpa only [Filter.Frequently,not_lt] using bad
  have pl (i) : (-H) (K.curve (p i)) = -d := by simp [plane]
  have strict (M) (off : (-H) M ≠ -d) : StrictAt (K.curve ∘ p) M :=
    pent M (by simpa using off)
  have opp : TestSigns true (fun x => (-H) (K.curve x)) (-d) p := by
    apply Or.inl
    simpa [Partner] using And.intro pos partner
  refine ⟨pos,?_⟩
  simpa [tipTime] using closed_marker_bound no ord pl strict opp

end Tame.Triangle
