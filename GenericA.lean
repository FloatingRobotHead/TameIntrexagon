module

public import Tame.LineFamily
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Choosing a center of projection

Every planar open piece of the second arc contains a basis element. As
that element is not straight, it determines the whole plane. Hence the
planes to avoid along the first arc form a countable family.
-/

namespace Tame.Directions
open Ray Set TopologicalSpace
noncomputable section

/-- A simultaneous choice off a countable family of planes on a parameter interval. -/
private theorem avoid_arc_planes {K : Knot} {U : Set ℝ} {ι : Type*} [Countable ι]
    (oU : IsOpen U) (neU : U.Nonempty) (H : ι → Space →ₗ[ℝ] ℝ) (d : ι → ℝ)
    (thin : ∀ i, ∀ W ⊆ U, IsOpen W → W.Nonempty → ¬ ∀ t ∈ W, H i (K.curve t) = d i) :
    ∃ A ∈ U, ∀ i, H i (K.curve A) ≠ d i := by
  letI : BaireSpace U := oU.baireSpace
  letI : Nonempty U := neU.to_subtype
  let S (i : ι) := {a : U | H i (K.curve a) ≠ d i}
  have op (i : ι) : IsOpen (S i) :=
    isOpen_ne_fun ((H i).continuous_of_finiteDimensional.comp
      (K.continuous.comp continuous_subtype_val)) continuous_const
  have de (i : ι) : Dense (S i) := by
    apply dense_iff_inter_open.mpr
    intro W oW nW
    by_contra h
    apply thin i (Subtype.val '' W) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      (oU.isOpenMap_subtype_val W oW) (nW.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact by_contra fun hn => h ⟨x,hx,hn⟩
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen op de).nonempty
  exact ⟨a,a.property,mem_iInter.mp ha⟩

/-- The differences within a non-straight planar arc span its direction plane. -/
private theorem ker_of_arc {K : Knot} {Z : Set ℝ} {z : ℝ} (hz : z ∈ Z)
    (noline : ∀ P n : Space, ¬ MapsTo K.curve Z (axisLine P n))
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hn : H ≠ 0) (h : ∀ t ∈ Z, H (K.curve t) = d) :
    Submodule.span ℝ ((fun t => K.curve t - K.curve z) '' Z) = H.ker := by
  let M := Submodule.span ℝ ((fun t => K.curve t - K.curve z) '' Z)
  have mem (t : ℝ) (ht : t ∈ Z) : K.curve t - K.curve z ∈ M :=
    Submodule.subset_span ⟨t,ht,rfl⟩
  have ex : ∃ t ∈ Z, K.curve t - K.curve z ≠ 0 := by
    by_contra! same
    apply noline (K.curve z) 0
    intro t ht
    change K.curve t - K.curve z ∈ Submodule.span ℝ {0}
    rw [same t ht]
    exact Submodule.zero_mem _
  obtain ⟨t,ht,ne⟩ := ex
  have dim : 1 < Module.finrank ℝ M := by
    rw [← finrank_span_singleton (K := ℝ) ne]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_le.mpr (singleton_subset_iff.mpr (mem t ht))) ?_
    intro eq
    apply noline (K.curve z) (K.curve t - K.curve z)
    intro s hs
    change K.curve s - K.curve z ∈ Submodule.span ℝ {K.curve t - K.curve z}
    rw [eq]
    exact mem s hs
  have sub : M ≤ H.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h s hs, h z hz, sub_self]
  have proper : H.ker ≠ ⊤ := fun eq => hn (LinearMap.ker_eq_top.mp eq)
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top, finrank_euclideanSpace_fin] at strict
  have bound := Submodule.finrank_mono sub
  change M = H.ker
  exact Submodule.eq_of_le_of_finrank_eq sub (by omega)

/-- Choose a center on the first arc so no plane through it contains any
open piece of the second arc. -/
theorem generic_A {K : Knot} {U V : Set ℝ}
    (oU : IsOpen U) (neU : U.Nonempty) (_oV : IsOpen V)
    (noline : ∀ W ⊆ U ∪ V, IsOpen W → W.Nonempty → ∀ P n : Space,
      ¬ MapsTo K.curve W (axisLine P n))
    (nocoplanar : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ∀ d : ℝ, ¬ ∀ t ∈ W ∪ Z, H (K.curve t) = d) :
    ∃ A ∈ U, ∀ Z ⊆ V, IsOpen Z → Z.Nonempty → ∀ H : Space →ₗ[ℝ] ℝ,
      H ≠ 0 → ¬ ∀ t ∈ Z, H (K.curve t - K.curve A) = 0 := by
  obtain ⟨B,ct,_,base⟩ := exists_countable_basis ℝ
  let J := {Z : Set ℝ | Z ∈ B ∧ Z ⊆ V ∧ Z.Nonempty ∧
    ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ ∀ t ∈ Z, H (K.curve t) = d}
  have cJ : J.Countable := ct.mono fun _ h => h.1
  letI : Countable J := cJ.to_subtype
  choose H d good using fun i : J => i.property.2.2.2
  have thin (i : J) (W : Set ℝ) (su : W ⊆ U) (op : IsOpen W) (ne : W.Nonempty) :
      ¬ ∀ t ∈ W, H i (K.curve t) = d i := by
    intro h
    apply nocoplanar W su op ne i i.property.2.1 (base.isOpen i.property.1)
      i.property.2.2.1 (H i) (good i).1 (d i)
    intro t ht
    exact ht.elim (h t) ((good i).2 t)
  obtain ⟨A,hA,avoid⟩ := avoid_arc_planes (K := K) oU neU H d thin
  refine ⟨A,hA,?_⟩
  rintro Z sv oz ⟨z,hz⟩ G gn h
  obtain ⟨T,ht,zt,tz⟩ := base.exists_subset_of_mem_open hz oz
  have g (t : ℝ) (tt : t ∈ T) : G (K.curve t) = G (K.curve A) :=
    sub_eq_zero.mp ((map_sub G _ _).symm.trans (h t (tz tt)))
  let i : J := ⟨T,ht,tz.trans sv,⟨z,zt⟩,G,G (K.curve A),gn,g⟩
  have nl := noline T ((tz.trans sv).trans subset_union_right) (base.isOpen ht) ⟨z,zt⟩
  have eq : G.ker = (H i).ker :=
    (ker_of_arc zt nl gn g).symm.trans (ker_of_arc zt nl (good i).1 (good i).2)
  have mem : K.curve A - K.curve z ∈ G.ker := by
    simp only [LinearMap.mem_ker, map_sub, g z zt, sub_self]
  rw [eq,LinearMap.mem_ker,map_sub,(good i).2 z zt] at mem
  exact avoid i (sub_eq_zero.mp mem)

end
end Tame.Directions
