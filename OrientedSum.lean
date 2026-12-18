module

public import OrientedCubical
public import Tame.GridSum
public import Tame.GridFace

@[expose] public section

/-!
# Oriented sums over a cubical grid

Interior faces cancel along each coordinate line. The sign of that
coordinate multiplies the resulting boundary difference. Opposite faces
of a periodic direction have equal volume when their colors agree.
-/

namespace Tame.Oriented
open Function
open Tame.Grid (Pt step step_update corners mem_corners)

variable {ι : Type} [LinearOrder ι] {d : ℕ}

section
variable [Fintype ι]

def total (N : ℕ) (S : Finset ι) (F : Pt ι → ZMod d) : ZMod d :=
  ∑ p ∈ corners N S, F p

theorem total_congr (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod d}
    (h : ∀ p, F p = G p) : total N S F = total N S G := by
  rw [funext h]

theorem total_congr_on (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod d}
    (h : ∀ p : Pt ι, (∀ i ∈ S, p i < N) → (∀ i ∉ S, p i = 0) → F p = G p) :
    total N S F = total N S G := by
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (mem_corners.mp hp).1 (mem_corners.mp hp).2

@[simp] theorem total_zero (N : ℕ) (S : Finset ι) : total (d := d) N S (fun _ => 0) = 0 := by
  simp [total]

@[simp] theorem total_empty (N : ℕ) (F : Pt ι → ZMod d) : total N ∅ F = F 0 := by
  have eq : corners N (∅ : Finset ι) = {0} := by
    ext p
    simp [mem_corners, funext_iff]
  simp [total, eq]

/-- The corner splits uniquely as a corner of the lower face and a
coordinate in the half-open interval from zero to N. -/
theorem total_slice (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod d) :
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
theorem total_difference (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod d) :
    total N S (fun p => F (step i p) - F p) =
      total N (S.erase i) (fun p => F (Function.update p i N) - F (Function.update p i 0)) := by
  rw [total_slice N hi]
  apply total_congr
  intro q
  simp only [step, Function.update_self, Function.update_idem]
  exact Finset.sum_range_sub (fun k => F (Function.update q i k)) N

/-- Discrete Stokes formula for a cubical cochain on the full grid. -/
theorem stokes (N : ℕ) (S : Finset ι) (A : Finset ι → Pt ι → ZMod d) :
    total N S (cob A S) = ∑ i ∈ S, sign d S i * total N (S.erase i)
      (fun p => A (S.erase i) (Function.update p i N) -
        A (S.erase i) (Function.update p i 0)) := by
  unfold total cob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum]
  exact congrArg (sign d S i * ·) (total_difference N hi (A (S.erase i)))

end

theorem vol_faces (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι)
    (p : Pt ι) {i : ι} {N : ℕ} (outside : i ∉ S)
    (eq : ∀ j ∈ l, ∀ q, f j (update q i N) = f j (update q i 0)) :
    vol f l S (update p i N) = vol f l S (update p i 0) := by
  induction l generalizing S p with
  | nil => rfl
  | cons k l ih =>
    rw [vol, cob, cob]
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j ≠ i := fun he => outside (he ▸ hj)
    have out : i ∉ S.erase j := fun hi => outside (Finset.mem_of_mem_erase hi)
    have e := ih (S.erase j) (outside := out) (eq := fun a ha => eq a (List.mem_cons_of_mem _ ha))
    rw [step_update ne, step_update ne, e (step j p), e p,
      eq k (by simp),eq k (by simp)]

/-- A normal color equals one at the lower face and zero at the upper
face. This convention lets each induction step retain the base at zero. -/
def Walls (N : ℕ) (f : ι → Pt ι → ZMod d) (l : List ι) : Prop :=
  ∀ i ∈ l, ∀ p : Pt ι, (p i = 0 → f i p = 1) ∧ (p i = N → f i p = 0)

end Tame.Oriented
