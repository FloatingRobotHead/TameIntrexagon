module
public import PLThree
public import TerminalCells

/-!
# Simultaneous planar tests and a triangle cover of the square

Collect all the half-plane inequalities of the prescribed regions.
The two triangles on either side of the main diagonal of the square
give a cover by convex hulls of at most three points.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem planar_signs {ι : Type} [Finite ι] (R : ι → Set Plane)
    (poly : ∀ i, PolyhedralOn univ (R i)) :
    ∃ (K : Type) (_ : Fintype K) (p : K → AffineTest Plane),
      ∀ i, ∀ x ∈ R i, ∀ y : Plane,
        (∀ j, 0 ≤ (p j).eval x → 0 ≤ (p j).eval y) → y ∈ R i := by
  classical
  choose J fin c a b eq using poly
  letI : ∀ i, Finite (J i) := fin
  let K := Σ i, J i
  let p : K → AffineTest Plane := fun j =>
    ⟨(-a j.1 j.2) • LinearMap.fst ℝ ℝ ℝ + (-b j.1 j.2) • LinearMap.snd ℝ ℝ ℝ,c j.1 j.2⟩
  have test (i : ι) (j : J i) (x : Plane) :
      0 ≤ (p ⟨i,j⟩).eval x ↔ c i j + a i j * x.1 + b i j * x.2 ≤ 0 := by
    simp only [p,AffineTest.eval,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
    constructor <;> intro h <;> linarith
  refine ⟨K,Fintype.ofFinite _,p,?_⟩
  intro i x hx y sub
  rw [eq] at hx ⊢
  exact ⟨mem_univ _,fun j => (test i j y).mp (sub ⟨i,j⟩ ((test i j x).mpr (hx.2 j)))⟩

private def corners : Bool → Fin 3 → Plane
  | false => ![(-1,-1),(1,-1),(1,1)]
  | true => ![(-1,-1),(-1,1),(1,1)]

private theorem corner_mix (d : Bool) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (sum : a + b + c = 1) :
    a • corners d 0 + b • corners d 1 + c • corners d 2 ∈ convexHull ℝ (range (corners d)) := by
  let w : Fin 3 → ℝ := ![a,b,c]
  have nonneg (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  have tot : ∑ i, w i = 1 := by rw [Fin.sum_univ_three]; exact sum
  have mix : ∑ i, w i • corners d i ∈ convexHull ℝ (range (corners d)) :=
    (convex_convexHull ℝ _).sum_mem nonneg tot
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  rw [Fin.sum_univ_three] at mix
  exact mix

theorem slab_hulls : FiniteHulls slab 3 := by
  apply finite_hulls (C := univ) (s := fun d => range (corners d)) finite_univ
  · intro d _
    refine ⟨finite_range _,?_⟩
    simpa using (Set.ncard_image_le (f := corners d) (finite_univ : (univ : Set (Fin 3)).Finite))
  apply Set.Subset.antisymm
  · rintro ⟨x,y⟩ h
    simp only [slab,mem_setOf_eq,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at h
    rcases le_total y x with lo|hi
    · refine mem_iUnion₂.mpr ⟨false,mem_univ _,?_⟩
      have mix := corner_mix false ((1-x)/2) ((x-y)/2) ((1+y)/2)
        (by linarith [h.1.2]) (by linarith) (by linarith [h.2.1]) (by ring)
      convert mix using 1
      ext <;> simp [corners] <;> ring
    refine mem_iUnion₂.mpr ⟨true,mem_univ _,?_⟩
    have mix := corner_mix true ((1-y)/2) ((y-x)/2) ((1+x)/2)
      (by linarith [h.2.2]) (by linarith) (by linarith [h.1.1]) (by ring)
    convert mix using 1
    ext <;> simp [corners] <;> ring
  apply iUnion₂_subset
  intro d _
  apply convexHull_min _ (PolyhedralOn.square.convex convex_univ)
  rintro _ ⟨i,rfl⟩
  cases d <;> fin_cases i <;> norm_num [corners,slab,Prod.norm_def]

end
end WeakSakuma
end
