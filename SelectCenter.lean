module

public import CutCenters
public import Tame.Statement
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Selecting a center for a projected path

Adjoin the countable set of three-way cuts to a countable dense set.
Avoid one plane through each pair of these points, allowing equal
points. The diagonal excludes the exceptional cuts. The other pairs
exclude any punctured component contained in a plane through the center.
-/

namespace Tame.Directions
open Set TopologicalSpace

private theorem plane_through_pair (u v : Space) :
    ∃ G : Space →ₗ[ℝ] ℝ, G ≠ 0 ∧ G u = 0 ∧ G v = 0 := by
  let w : Bool → Space := fun i => if i then u else v
  let M := Submodule.span ℝ (range w)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := w) eq
    norm_num [Space, finrank_euclideanSpace] at dim
  obtain ⟨G, gn, sub⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨G, gn, sub (Submodule.subset_span ⟨true,rfl⟩),
    sub (Submodule.subset_span ⟨false,rfl⟩)⟩

/-- Two distinct points in the affine slice determine the linear plane. -/
private theorem ker_pair {u v : Space} (ne : u ≠ v) (L : Space →ₗ[ℝ] ℝ)
    (lu : L u = 1) (lv : L v = 1) (H : Space →ₗ[ℝ] ℝ) (hn : H ≠ 0)
    (hu : H u = 0) (hv : H v = 0) : Submodule.span ℝ {u,v} = H.ker := by
  have nz : u ≠ 0 := by intro h; simp [h] at lu
  have dim : 1 < Module.finrank ℝ (Submodule.span ℝ ({u,v} : Set Space)) := by
    rw [← finrank_span_singleton (K := ℝ) nz]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro eq
    have mem : v ∈ Submodule.span ℝ ({u} : Set Space) := by
      rw [eq]
      exact Submodule.subset_span (by simp)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp mem
    have one : r = 1 := by simpa [lu, lv] using congrArg L hr
    exact ne (by simpa [one] using hr)
  have sub : Submodule.span ℝ {u,v} ≤ H.ker := by
    apply Submodule.span_le.mpr
    simp [insert_subset_iff, hu, hv]
  have proper : H.ker ≠ ⊤ := fun eq => hn (LinearMap.ker_eq_top.mp eq)
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top, finrank_euclideanSpace_fin] at strict
  have bound := Submodule.finrank_mono sub
  exact Submodule.eq_of_le_of_finrank_eq sub (by omega)

private theorem avoid_linear_planes {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty)
    (f : ℝ → Space) (cf : ContinuousOn f V)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    {ι : Type*} [Countable ι] (G : ι → Space →ₗ[ℝ] ℝ) (gn : ∀ i, G i ≠ 0) :
    ∃ t ∈ V, ∀ i, G i (f t) ≠ 0 := by
  letI : BaireSpace V := oV.baireSpace
  letI : Nonempty V := neV.to_subtype
  let U (i : ι) : Set V := {t | G i (f t) ≠ 0}
  have op (i : ι) : IsOpen (U i) :=
    isOpen_ne_fun ((G i).continuous_of_finiteDimensional.comp cf.restrict) continuous_const
  have de (i : ι) : Dense (U i) := by
    apply dense_iff_inter_open.mpr
    intro W oW neW
    by_contra miss
    apply gen (Subtype.val '' W) (by rintro _ ⟨t, _, rfl⟩; exact t.property)
      (oV.isOpenMap_subtype_val W oW) (neW.image _) _ (gn i)
    rintro _ ⟨t, ht, rfl⟩
    exact by_contra fun h => miss ⟨t, ht, h⟩
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen op de).nonempty
  exact ⟨t, t.property, mem_iInter.mp ht⟩

theorem select_center {P : Set Space} [ConnectedSpace P] [LocallyConnectedSpace P]
    {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty) (f : ℝ → Space)
    (cf : ContinuousOn f V) (hf : ∀ t ∈ V, f t ∈ P)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ p ∈ P, L p = 1) :
    ∃ t ∈ V, ∃ d : P, d.val = f t ∧
      (∀ a b c : ↥({d}ᶜ : Set P), connectedComponent a = connectedComponent b ∨
        connectedComponent a = connectedComponent c ∨ connectedComponent b = connectedComponent c) ∧
      (∀ a : ↥({d}ᶜ : Set P), ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → H d = 0 →
        ∃ b ∈ connectedComponent a, H b.val.val ≠ 0) := by
  obtain ⟨E, ec, cuts⟩ := countable_cut_centers_subtype P
  obtain ⟨D, dc, dense⟩ := exists_countable_dense P
  let A := D ∪ E
  letI : Countable A := (dc.union ec).to_subtype
  choose G gn gu gv using fun i : A × A => plane_through_pair i.1.val.val i.2.val.val
  obtain ⟨t, ht, avoids⟩ := avoid_linear_planes oV neV f cf gen G gn
  let d : P := ⟨f t, hf t ht⟩
  have away : d ∉ E := by
    intro he
    let p : A := ⟨d, Or.inr he⟩
    exact avoids (p,p) (gu (p,p))
  refine ⟨t, ht, d, rfl, cuts d away, ?_⟩
  intro a H hn hd
  by_contra! flat
  obtain ⟨p, hp, q, hq, dp, dq, ne⟩ := puncture_component_dense_pair dense a
  let i : A × A := (⟨p.val, Or.inl dp⟩, ⟨q.val, Or.inl dq⟩)
  have neq : p.val.val ≠ q.val.val := fun h => ne (Subtype.ext h)
  have eq := ker_pair neq L (hL _ p.val.property) (hL _ q.val.property)
  have same : H.ker = (G i).ker :=
    (eq H hn (flat p hp) (flat q hq)).symm.trans (eq (G i) (gn i) (gu i) (gv i))
  apply avoids i
  change d.val ∈ (G i).ker
  rw [← same]
  exact hd

end Tame.Directions
