module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-!
# Finite fibers of maps with finitely many affine formulas

Avoiding the affine images of the singular formulas leaves at most one
preimage per formula. This does not require any hypothesis on how the
formulas are selected, or even continuity of the map.
-/
namespace Tame
open Set Function Topology
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "Piece" => ((P →L[ℝ] P) × P)

private theorem regular_value_open (a : Piece) :
    ∃ U : Set P, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, {x | a.1 x + a.2 = p}.Finite := by
  let L := a.1.toLinearMap
  by_cases inj : Injective L
  · refine ⟨univ,isOpen_univ,dense_univ,fun p _ => Set.Subsingleton.finite ?_⟩
    intro x hx y hy
    exact inj (add_right_cancel (Eq.trans hx (Eq.symm hy)))
  have small : Dense (L.range : Set P)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
    intro h
    exact inj (LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (L.range.eq_top_of_nonempty_interior' h)))
  let T := Homeomorph.subRight a.2
  refine ⟨T ⁻¹' (L.range : Set P)ᶜ,
    L.range.closed_of_finiteDimensional.isOpen_compl.preimage T.continuous,
    small.preimage T.isOpenMap,?_⟩
  intro p hp
  apply Set.Subsingleton.finite
  intro x hx
  apply False.elim
  apply hp
  exact ⟨x,(eq_sub_iff_add_eq).mpr hx⟩

theorem plane_perturb (F : P → P)
    (pl : ∃ S : Set Piece, S.Finite ∧ ∀ x, ∃ a ∈ S, F x = a.1 x + a.2)
    {ε : ℝ} (he : 0 < ε) : ∃ p : P, ‖p‖ < ε ∧ {x | F x = p}.Finite := by
  obtain ⟨S,hS,pick⟩ := pl
  letI : Countable S := hS.countable.to_subtype
  choose U op den fin using regular_value_open
  have dense : Dense (⋂ i : S, U i.val) :=
    dense_iInter_of_isOpen (fun i => op i.val) (fun i => den i.val)
  obtain ⟨p,good,small⟩ := dense.exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball.mpr he : (Metric.ball (0:P) ε).Nonempty)
  refine ⟨p,by simpa [Metric.mem_ball] using small,?_⟩
  have each : ∀ a ∈ S, {x | a.1 x + a.2 = p}.Finite :=
    fun a ha => fin a p (mem_iInter.mp good ⟨a,ha⟩)
  apply (hS.biUnion each).subset
  intro x hx
  obtain ⟨a,ha,e⟩ := pick x
  exact mem_biUnion ha (e.symm.trans hx)

end
end Tame
