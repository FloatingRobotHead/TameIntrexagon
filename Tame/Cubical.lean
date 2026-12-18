module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cubical cochains with coefficients modulo two

A face is specified by its set of variable coordinates and its lower
corner. The coboundary sums the differences across opposite faces.
An iterated coboundary gives the volume cochain for an ordered list of
coordinate functions.
-/

namespace Tame.Grid

abbrev Pt (ι : Type) := ι → ℕ

variable {ι : Type} [DecidableEq ι]

def step (i : ι) (p : Pt ι) : Pt ι := Function.update p i (p i + 1)

def cob (A : Finset ι → Pt ι → ZMod 2) (S : Finset ι) (p : Pt ι) :=
  ∑ i ∈ S, (A (S.erase i) (step i p) - A (S.erase i) p)

def vol (f : ι → Pt ι → ZMod 2) : List ι → Finset ι → Pt ι → ZMod 2
  | [] => fun _ _ => 1
  | i :: l => cob (fun T q => f i q * vol f l T q)

@[simp] theorem step_self (i : ι) (p : Pt ι) : step i p i = p i + 1 :=
  Function.update_self _ _ _

theorem step_of_ne {i j : ι} (h : j ≠ i) (p : Pt ι) : step i p j = p j :=
  Function.update_of_ne h _ _

theorem step_comm (i j : ι) (p : Pt ι) : step i (step j p) = step j (step i p) := by
  by_cases ij : i = j
  · rw [ij]
  funext k
  by_cases ki : k = i
  · subst k
    rw [step_self,step_of_ne ij,step_of_ne ij,step_self]
  by_cases kj : k = j
  · subst k
    rw [step_of_ne ki,step_self,step_self,step_of_ne ki]
  rw [step_of_ne ki,step_of_ne kj,step_of_ne kj,step_of_ne ki]

/-- Pair the two orders of erasing distinct directions. There are no fixed
pairs, and each summand equals the one obtained by reversing the order. -/
theorem cob_cob (A : Finset ι → Pt ι → ZMod 2) (S : Finset ι) (p : Pt ι) :
    cob (cob A) S p = 0 := by
  let B (i j : ι) :=
    (A ((S.erase i).erase j) (step j (step i p)) - A ((S.erase i).erase j) (step i p)) -
    (A ((S.erase i).erase j) (step j p) - A ((S.erase i).erase j) p)
  have sym (i j : ι) : B i j = B j i := by
    unfold B
    rw [Finset.erase_right_comm (a := i) (b := j),step_comm j i]
    ring
  have expand : cob (cob A) S p = ∑ i ∈ S, ∑ j ∈ S.erase i, B i j := by
    apply Finset.sum_congr rfl
    intro i _
    unfold B
    rw [Finset.sum_sub_distrib]
    rfl
  rw [expand,Finset.sum_sigma' S (fun i => S.erase i) B]
  refine Finset.sum_involution (fun a _ => ⟨a.2,a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change B i j + B j i = 0
    rw [sym i j,ZModModule.add_self]
  · rintro ⟨i,j⟩ h _ e
    exact Finset.ne_of_mem_erase (Finset.mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj,Finset.mem_erase.mpr ⟨ji.symm,hi⟩⟩
  · intro _ _
    rfl

theorem cob_vol (f : ι → Pt ι → ZMod 2) (l : List ι) (S : Finset ι) (p : Pt ι) :
    cob (vol f l) S p = 0 := by
  cases l with
  | nil => simp [cob,vol]
  | cons i l => exact cob_cob (fun T q => f i q * vol f l T q) S p

/-- At the head of the list only the lower corner and its immediate
neighbors enter the coboundary. -/
theorem vol_zero_head (f : ι → Pt ι → ZMod 2) (i : ι) (l : List ι)
    (S : Finset ι) (p : Pt ι) (h : ∀ j ∈ S, f i (step j p) = f i p) :
    vol f (i :: l) S p = 0 := by
  calc
    _ = f i p * cob (vol f l) S p := by
      rw [vol,cob,cob,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj,mul_sub]
    _ = 0 := by rw [cob_vol,mul_zero]

/-- If any listed coordinate is constant on the vertices of a cube,
the volume on that cube vanishes. The list may have repetitions, and no
cardinality hypothesis on the directions is needed. -/
theorem vol_zero (f : ι → Pt ι → ZMod 2) (l : List ι) (S : Finset ι) (p : Pt ι)
    {i : ι} (hi : i ∈ l)
    (const : ∀ q : Pt ι, (∀ j ∈ S, p j ≤ q j ∧ q j ≤ p j + 1) →
      (∀ j ∉ S, q j = p j) → f i q = f i p) :
    vol f l S p = 0 := by
  induction l generalizing S p with
  | nil => simp at hi
  | cons a l ih =>
    have edge (j : ι) (hj : j ∈ S) : f i (step j p) = f i p := by
      apply const
      · intro k _
        by_cases h : k = j
        · subst k
          rw [step_self]
          exact ⟨Nat.le_succ _,le_rfl⟩
        rw [step_of_ne h]
        exact ⟨le_rfl,Nat.le_succ _⟩
      · intro k hk
        exact step_of_ne (fun e : k = j => hk (e.symm ▸ hj)) p
    rcases List.mem_cons.mp hi with e|h
    · subst a
      exact vol_zero_head f i l S p edge
    rw [vol,cob]
    apply Finset.sum_eq_zero
    intro j hj
    have lower : vol f l (S.erase j) p = 0 := by
      apply ih _ _ h
      intro q inside outside
      apply const
      · intro k hk
        by_cases e : k = j
        · subst k
          rw [outside j (Finset.notMem_erase _ _)]
          exact ⟨le_rfl,Nat.le_succ _⟩
        exact inside k (Finset.mem_erase.mpr ⟨e,hk⟩)
      · exact fun k hk => outside k (fun m => hk (Finset.mem_of_mem_erase m))
    have upper : vol f l (S.erase j) (step j p) = 0 := by
      apply ih _ _ h
      intro q inside outside
      rw [edge j hj]
      apply const
      · intro k hk
        by_cases e : k = j
        · subst k
          rw [outside j (Finset.notMem_erase _ _),step_self]
          exact ⟨Nat.le_succ _,le_rfl⟩
        simpa only [step_of_ne e] using inside k (Finset.mem_erase.mpr ⟨e,hk⟩)
      · intro k hk
        rw [outside k (fun m => hk (Finset.mem_of_mem_erase m))]
        exact step_of_ne (fun e : k = j => hk (e.symm ▸ hj)) p
    rw [lower,upper,mul_zero,mul_zero,sub_zero]

end Tame.Grid
