module

public import Tame.Cubical
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Summing cubical coboundaries

Slice the grid along a variable coordinate. Each slice parallel to this
coordinate contributes just the upper endpoint minus the lower endpoint.
The proof also allows a grid of side length zero and an empty set of axes.
-/

namespace Tame.Grid

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Lower corners of cells with variable coordinates in S. -/
def corners (N : ℕ) (S : Finset ι) : Finset (Pt ι) :=
  Fintype.piFinset (fun i => if i ∈ S then Finset.range N else {0})

theorem mem_corners {N : ℕ} {S : Finset ι} {p : Pt ι} :
    p ∈ corners N S ↔ (∀ i ∈ S, p i < N) ∧ (∀ i ∉ S, p i = 0) := by
  rw [corners, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h, k⟩ i
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simpa [hi] using k i hi

def total (N : ℕ) (S : Finset ι) (F : Pt ι → ZMod 2) : ZMod 2 :=
  ∑ p ∈ corners N S, F p

theorem total_congr (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod 2}
    (h : ∀ p, F p = G p) : total N S F = total N S G := by
  rw [funext h]

theorem total_congr_on (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod 2}
    (h : ∀ p : Pt ι, (∀ i ∈ S, p i < N) → (∀ i ∉ S, p i = 0) → F p = G p) :
    total N S F = total N S G := by
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (mem_corners.mp hp).1 (mem_corners.mp hp).2

@[simp] theorem total_zero (N : ℕ) (S : Finset ι) : total N S (fun _ => 0) = 0 := by
  simp [total]

@[simp] theorem total_empty (N : ℕ) (F : Pt ι → ZMod 2) : total N ∅ F = F 0 := by
  have eq : corners N (∅ : Finset ι) = {0} := by
    ext p
    simp [mem_corners, funext_iff]
  simp [total, eq]

/-- The corner splits uniquely as a corner of the lower face and a
coordinate in the half-open interval from zero to N. -/
theorem total_slice (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod 2) :
    total N S F = total N (S.erase i)
      (fun q => ∑ k ∈ Finset.range N, F (Function.update q i k)) := by
  unfold total
  rw [← Finset.sum_product _ _ (fun a : Pt ι × ℕ => F (Function.update a.1 i a.2))]
  refine Finset.sum_bij' (fun p _ => (Function.update p i 0, p i))
    (fun a _ => Function.update a.1 i a.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨bound, zero⟩ := mem_corners.mp hp
    refine Finset.mem_product.mpr ⟨mem_corners.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr (bound i hi)⟩
    · intro j hj
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
      simpa only [Function.update_of_ne ne] using bound j mem
    · intro j hj
      by_cases ne : j = i
      · subst j; exact Function.update_self _ _ _
      · simp only [Function.update_of_ne ne]
        exact zero j (fun mem => hj (Finset.mem_erase.mpr ⟨ne,mem⟩))
  · rintro ⟨q,k⟩ h
    obtain ⟨hq,hk⟩ := Finset.mem_product.mp h
    obtain ⟨bound,zero⟩ := mem_corners.mp hq
    refine mem_corners.mpr ⟨?_,?_⟩
    · intro j hj
      by_cases ne : j = i
      · subst j; simp only [Function.update_self]; exact Finset.mem_range.mp hk
      · simp only [Function.update_of_ne ne]
        exact bound j (Finset.mem_erase.mpr ⟨ne,hj⟩)
    · intro j hj
      simp only [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact zero j (fun mem => hj (Finset.mem_erase.mp mem).2)
  · intro p _
    simp only [Function.update_idem, Function.update_eq_self]
  · rintro ⟨q,k⟩ h
    have hz : q i = 0 :=
      (mem_corners.mp (Finset.mem_product.mp h).1).2 i (Finset.notMem_erase _ _)
    simp only [Function.update_idem, Function.update_self, ← hz, Function.update_eq_self]
  · intro p _
    simp only [Function.update_idem, Function.update_eq_self]

/-- Interior faces cancel pairwise on each line of cells. -/
theorem total_difference (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod 2) :
    total N S (fun p => F (step i p) - F p) =
      total N (S.erase i) (fun p => F (Function.update p i N) - F (Function.update p i 0)) := by
  rw [total_slice N hi]
  apply total_congr
  intro q
  simp only [step, Function.update_self, Function.update_idem]
  exact Finset.sum_range_sub (fun k => F (Function.update q i k)) N

/-- Discrete Stokes formula for a cubical cochain on the full grid. -/
theorem stokes (N : ℕ) (S : Finset ι) (A : Finset ι → Pt ι → ZMod 2) :
    total N S (cob A S) = ∑ i ∈ S, total N (S.erase i)
      (fun p => A (S.erase i) (Function.update p i N) -
        A (S.erase i) (Function.update p i 0)) := by
  unfold total cob
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => total_difference N hi (A (S.erase i))

end Tame.Grid
