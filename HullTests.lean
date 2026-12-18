module
public import FiniteCells

/-!
# Finite halfspace tests for a finite convex hull

Lift a point x to (x,1). Adding one ray to a cone eliminates one
nonnegative coefficient. The new inequalities are the original
zero-slope inequalities, the upper bounds against zero and the
comparisons of each lower bound with each upper bound. The proof
also handles hulls of empty sets and hulls of deficient dimension.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

namespace HullTest

variable {F : Type} [AddCommGroup F] [Module ℝ F] {I : Type} [Finite I]

/-- Eliminate a nonnegative coefficient of v by taking the largest
lower bound, allowing zero as a bound. -/
theorem add_ray (p : I → F →ₗ[ℝ] ℝ) (v : F) :
    ∃ (J : Type) (_ : Finite J) (q : J → F →ₗ[ℝ] ℝ), ∀ y : F,
      (∀ j, 0 ≤ q j y) ↔ ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ p i (y - t • v) := by
  let A := {i : I // 0 ≤ p i v}
  let B := {i : I // p i v < 0}
  let q : A ⊕ (A × B) → F →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => p i.val) (fun z =>
      (p z.1.val v) • p z.2.val - (p z.2.val v) • p z.1.val)
  refine ⟨_,inferInstance,q,fun y => ?_⟩
  simp only [map_sub,map_smul,smul_eq_mul,sub_nonneg]
  constructor
  · intro good
    let bound : Option B → ℝ
      | none => 0
      | some j => p j.val y / p j.val v
    obtain ⟨k,best⟩ := Finite.exists_max bound
    refine ⟨bound k,best none,fun i => ?_⟩
    rcases lt_or_ge (p i v) 0 with n|a
    · exact (div_le_iff_of_neg n).mp (best (some ⟨i,n⟩))
    have pos : 0 ≤ p i y := good (.inl ⟨i,a⟩)
    cases k with
    | none =>
      change 0 * _ ≤ _
      rwa [zero_mul]
    | some j =>
      have cmp := good (.inr (⟨i,a⟩,j))
      change 0 ≤ p i v * p j.val y - p j.val v * p i y at cmp
      change (p j.val y / p j.val v) * p i v ≤ p i y
      rw [div_mul_eq_mul_div,div_le_iff_of_neg j.property]
      linarith
  rintro ⟨t,ht,h⟩ (i | ⟨i,j⟩)
  · exact (mul_nonneg ht i.property).trans (h i.val)
  change 0 ≤ p i.val v * p j.val y - p j.val v * p i.val y
  have h₁ := mul_le_mul_of_nonneg_left (h j.val) i.property
  have h₂ := mul_le_mul_of_nonpos_left (h i.val) j.property.le
  linarith

theorem origin [FiniteDimensional ℝ F] :
    ∃ (J : Type) (_ : Finite J) (p : J → F →ₗ[ℝ] ℝ), ∀ y : F, (∀ i, 0 ≤ p i y) ↔ y = 0 := by
  let b := Module.finBasis ℝ F
  let p : Bool × Fin (Module.finrank ℝ F) → F →ₗ[ℝ] ℝ :=
    fun z => if z.1 then b.coord z.2 else - b.coord z.2
  refine ⟨_,inferInstance,p,fun y => ⟨fun h => ?_,?_⟩⟩
  · apply b.ext_elem
    intro i
    have u : 0 ≤ b.coord i y := h (true,i)
    have v : 0 ≤ -(b.coord i y) := h (false,i)
    rw [map_zero]
    exact le_antisymm (neg_nonneg.mp v) u
  rintro rfl i
  rw [map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous form of the hull. -/
def Fits (s : Set E) (y : E × ℝ) :=
  y = 0 ∨ ∃ (x : E) (r : ℝ), x ∈ convexHull ℝ s ∧ 0 < r ∧ y = r • (x,(1:ℝ))

theorem fits_insert {s : Set E} {z : E × ℝ} (hz : Fits s z) (v : E)
    {t : ℝ} (ht : 0 ≤ t) : Fits (insert v s) (z + t • (v,1)) := by
  have m : v ∈ convexHull ℝ (insert v s) := subset_convexHull ℝ _ (mem_insert _ _)
  rcases hz with rfl|⟨x,r,hx,hr,rfl⟩
  · rw [zero_add]
    rcases ht.eq_or_lt with e|p
    · exact .inl (by rw [← e,zero_smul])
    exact .inr ⟨v,t,m,p,rfl⟩
  have h : 0 < r + t := add_pos_of_pos_of_nonneg hr ht
  have a : x ∈ convexHull ℝ (insert v s) := convexHull_mono (subset_insert _ _) hx
  have eq : r / (r+t) + t / (r+t) = 1 := by rw [← add_div,div_self h.ne']
  have mem := (convex_convexHull ℝ (insert v s)) a m (div_nonneg hr.le h.le)
    (div_nonneg ht h.le) eq
  refine .inr ⟨_,r+t,mem,h,Prod.ext ?_ ?_⟩
  · change r • x + t • v = (r+t) • ((r/(r+t)) • x + (t/(r+t)) • v)
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  · change r*1+t*1 = (r+t)*1
    simp

variable [FiniteDimensional ℝ E]

theorem homogeneous (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      (∀ x ∈ s, ∀ i, 0 ≤ p i (x,1)) ∧ (∀ y, (∀ i, 0 ≤ p i y) → Fits s y) := by
  induction s,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨J,fin,p,h⟩ := origin (F := E × ℝ)
    exact ⟨J,fin,p,by simp,fun y a => .inl ((h y).mp a)⟩
  | @insert v s _ _ ih =>
    obtain ⟨I,fin,p,base,suff⟩ := ih
    obtain ⟨J,fin',q,hq⟩ := add_ray p (v,(1:ℝ))
    refine ⟨J,fin',q,?_,fun y e => ?_⟩
    · rintro x (rfl|m)
      · exact (hq _).mpr ⟨1,zero_le_one,by simp⟩
      exact (hq _).mpr ⟨0,le_rfl,by simpa using base x m⟩
    obtain ⟨t,ht,good⟩ := (hq _).mp e
    simpa only [sub_add_cancel] using fits_insert (suff _ good) v ht

theorem criterion (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ p i (x,1) := by
  obtain ⟨J,fin',p,accept,inside⟩ := homogeneous s fin
  refine ⟨J,fin',p,fun x => ⟨fun hx i => ?_,fun h => ?_⟩⟩
  · have conv : Convex ℝ {y : E | 0 ≤ p i (y,1)} := by
      intro y hy z hz a b ha hb ab
      change 0 ≤ p i (a • y + b • z,1)
      have eq : (a • y + b • z,(1:ℝ)) = a • (y,(1:ℝ)) + b • (z,(1:ℝ)) :=
        Prod.ext rfl (by simp [ab])
      rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
    exact convexHull_min (fun y h => accept y h i) conv hx
  rcases inside _ h with bad|⟨v,t,hv,_,eq⟩
  · exact False.elim (one_ne_zero (congrArg Prod.snd bad))
  have e : 1 = t := by simpa using congrArg Prod.snd eq
  have xv : x = v := by simpa [← e] using congrArg Prod.fst eq
  exact xv.symm ▸ hv

end HullTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed affine halfspaces describing the hull exactly, in the
original ambient space. No auxiliary coordinates remain. -/
theorem hull_halfspaces (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ (p i).eval x := by
  obtain ⟨J,_,w,cut⟩ := HullTest.criterion s fin
  let p (i : J) : AffineTest E :=
    ⟨(w i).comp (LinearMap.inl ℝ E ℝ),- w i (0,1)⟩
  have eq (i) (x : E) : (p i).eval x = w i (x,1) := by
    change w i (x,0) - -w i (0,1) = w i (x,1)
    rw [sub_neg_eq_add,← map_add]
    simp
  refine ⟨J,Fintype.ofFinite J,p,fun x => ?_⟩
  simp only [eq,cut]

/-- Finite tests in the two-sign format used by the face arrangement. -/
theorem hull_tests (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x ∈ convexHull ℝ s, ∀ y : E, (∀ i, 0 ≤ (p i).eval x → 0 ≤ (p i).eval y) →
        (∀ i, (p i).eval x ≤ 0 → (p i).eval y ≤ 0) → y ∈ convexHull ℝ s := by
  obtain ⟨J,inst,p,h⟩ := hull_halfspaces s fin
  exact ⟨J,inst,p,fun x hx y pos _ => (h y).mpr (fun i => pos i ((h x).mp hx i))⟩

end
end WeakSakuma
end
