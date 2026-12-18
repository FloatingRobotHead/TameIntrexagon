module

public import PlaneCell
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Merging lattice squares into columns

Within each vertical strip, use the connected components of the union
of the vertical intervals. Each such component is a closed interval.
At any point at most two strips meet, and in each strip at most one
of the new rectangles contains the point.
-/
namespace Tame
open Set PlaneHull
local notation "P" => (ℝ × ℝ)

private theorem compact_vertical {V : Set ℝ} (cp : IsCompact V)
    {y : ℝ} (hy : y ∈ V) : IsCompact (connectedComponentIn V y) := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp cp
  rw [connectedComponentIn_eq_image hy]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem plane_columns {r : ℝ} (hr : 0 < r) (t : Finset (ℤ × ℤ)) :
    ∃ s : Finset (Set P), (⋃ i ∈ s, i) = (⋃ i ∈ t, cell r i) ∧
      (∀ i ∈ s, IsCompact i) ∧ (∀ i ∈ s, Convex ℝ i) ∧ (∀ i ∈ s, i.Nonempty) ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k) := by
  classical
  let J (n : ℤ) := Icc (r*n) (r*n+r)
  let V (n : ℤ) := ⋃ i ∈ t.filter (fun i => i.1 = n), J i.2
  let R (i : ℤ × ℤ) := J i.1 ×ˢ connectedComponentIn (V i.1) (r*i.2)
  have bot (n : ℤ) : r*n ∈ J n := left_mem_Icc.mpr (le_add_of_nonneg_right hr.le)
  have incl (i) (hi : i ∈ t) : J i.2 ⊆ V i.1 :=
    fun _ h => mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,h⟩
  have sub (i) (hi : i ∈ t) : cell r i ⊆ R i := fun _ h =>
    ⟨h.1,isPreconnected_Icc.subset_connectedComponentIn (bot _) (incl i hi) h.2⟩
  have adj {n m : ℤ} {x : ℝ} (hn : x ∈ J n) (hm : x ∈ J m) : n ≤ m+1 := by
    have h : r*n ≤ r*(m+1:ℝ) := by rw [mul_add,mul_one]; exact hn.1.trans hm.2
    exact_mod_cast (le_of_mul_le_mul_left h hr)
  have diff {i j : ℤ × ℤ} {x : P} (hi : x ∈ R i) (hj : x ∈ R j) (ne : R i ≠ R j) :
      i.1 ≠ j.1 := by
    intro e
    apply ne
    have a := connectedComponentIn_eq (show x.2 ∈ connectedComponentIn (V i.1) (r*i.2) from hi.2)
    have b := connectedComponentIn_eq (show x.2 ∈ connectedComponentIn (V j.1) (r*j.2) from hj.2)
    unfold R
    rw [a,b,e]
  refine ⟨t.image R,?_,?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨S,hS,h⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp
        (show x.2 ∈ V i.1 from connectedComponentIn_subset _ _ h.2)
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hj
      exact mem_iUnion₂.mpr ⟨j,mem,show x.1 ∈ J j.1 by rw [eq]; exact h.1,hv⟩
    intro hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨R i,Finset.mem_image_of_mem R hi,sub i hi h⟩
  · intro S hS
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    have cp : IsCompact (V i.1) := (t.filter _).finite_toSet.isCompact_biUnion
      (fun _ _ => isCompact_Icc)
    exact isCompact_Icc.prod (compact_vertical cp (incl i hi (bot _)))
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact (convex_Icc _ _).prod isPreconnected_connectedComponentIn.convex
  · intro S hS
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨(r*i.1,r*i.2),sub i hi ⟨bot _,bot _⟩⟩
  intro I hI J' hJ K hK
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hJ
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hK
  intro ij ik jk
  refine disjoint_left.mpr ?_
  rintro x ⟨hi,hj⟩ hk
  have d₁ := diff hi hj ij
  have d₂ := diff hi hk ik
  have d₃ := diff hj hk jk
  have a := adj hi.1 hj.1
  have b := adj hj.1 hi.1
  have c := adj hi.1 hk.1
  have d := adj hk.1 hi.1
  have e := adj hj.1 hk.1
  have f := adj hk.1 hj.1
  omega

end Tame
