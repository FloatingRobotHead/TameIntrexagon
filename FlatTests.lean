module
public import FlatCover

/-!
# Cutting a finite family of affine flats into sign cells

Quotient coordinates detect membership of a flat. At a sign cell in
the flat, every tangent vector annihilates those coordinates and
therefore belongs to the direction of the flat.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem one_flat (a : AffineSubspace ℝ E) :
    ∃ (J : Type) (_ : Fintype J) (t : J → AffineTest E),
      ∀ x, x ∈ a ↔ ∀ j, (t j).eval x = 0 := by
  by_cases h : ∃ x, x ∈ a
  · obtain ⟨y,hy⟩ := h
    let b := Module.finBasis ℝ (E ⧸ a.direction)
    let q := a.direction.mkQ
    refine ⟨Fin (Module.finrank ℝ (E ⧸ a.direction)),inferInstance,
      fun i => ⟨(b.coord i).comp q,b.coord i (q y)⟩,?_⟩
    intro x
    have eq : x ∈ a ↔ q x = q y := by
      rw [show q x = q y ↔ x-y ∈ a.direction from Submodule.Quotient.eq a.direction]
      simpa using AffineSubspace.vadd_mem_iff_mem_direction (x-y) hy
    rw [eq]
    constructor
    · intro e i
      exact sub_eq_zero.mpr (congrArg (b.coord i) e)
    · intro e
      exact b.ext_elem fun i => sub_eq_zero.mp (e i)
  refine ⟨Unit,inferInstance,fun _ => ⟨0,1⟩,fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,?_⟩⟩
  intro e
  have bad : (0:ℝ) - 1 = 0 := e ()
  norm_num at bad

theorem flat_tests {P L : Set (AffineSubspace ℝ E)} (p : P.Finite) (l : L.Finite) :
    ∃ (J : Type) (_ : Fintype J) (test : J → AffineTest E),
      ∀ a ∈ P ∪ L, ∃ S : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ S, (test j).eval x = 0 := by
  letI := (p.union l).fintype
  choose I inst t eq using fun a : ↥(P ∪ L) => one_flat a.val
  letI : ∀ a, Fintype (I a) := inst
  refine ⟨Σ a, I a,inferInstance,fun j => t j.1 j.2,?_⟩
  intro a ha
  let b : ↥(P ∪ L) := ⟨a,ha⟩
  refine ⟨range (fun j => (⟨b,j⟩ : Σ c, I c)),?_⟩
  intro x
  rw [show x ∈ a ↔ _ from eq b x]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i
  exact fun h i => h _ (mem_range_self i)

namespace FiniteCells
variable {J : Type} [Fintype J] (A : FiniteCells E J)

theorem tangent_le_direction {i : A.V} {a : AffineSubspace ℝ E}
    (mem : A.center i ∈ a)
    (test : ∃ S : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ S, (A.test j).eval x = 0) :
    A.tangent i ≤ a.direction := by
  obtain ⟨S,s⟩ := test
  intro v hv
  apply (AffineSubspace.vadd_mem_iff_mem_direction v mem).mp
  apply (s _).mpr
  intro j hj
  have hx := (s _).mp mem j hj
  have z := A.mem_tangent.mp hv j hx
  rw [vadd_eq_add,AffineTest.eval,map_add,z,zero_add]
  exact hx

theorem flat_dim {P : Set (AffineSubspace ℝ E)}
    (bound : ∀ a ∈ P, Module.finrank ℝ a.direction ≤ 2)
    (cover : ∀ x ∈ A.region, ∃ a ∈ P, x ∈ a)
    (tests : ∀ a ∈ P, ∃ S : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ S, (A.test j).eval x = 0)
    (u : A.V → ℝ) (hu : u ∈ A.K.points) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 3 := by
  have inj : InjOn A.rank {i | u i ≠ 0} :=
    fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (_ : u i ≠ 0) : A.rank i ∈ (↑(Finset.range 3) : Set ℕ) := by
    obtain ⟨a,ha,m⟩ := cover _ (A.center_mem i)
    have le := Submodule.finrank_mono (A.tangent_le_direction m (tests a ha))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le.trans (bound a ha)))
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans_eq (by
    rw [Set.ncard_coe_finset,Finset.card_range])

end FiniteCells
end
end WeakSakuma
end
