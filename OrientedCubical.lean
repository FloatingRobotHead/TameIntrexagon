module

public import Tame.Cubical

@[expose] public section

/-! Oriented cubical cochains over arbitrary residue rings.
The position of a direction in the increasing list of axes determines
the sign of its opposite-face difference. -/
namespace Tame.Oriented
open Tame.Grid

variable {ι : Type} [LinearOrder ι] {d : ℕ}

def sign (d : ℕ) (S : Finset ι) (i : ι) : ZMod d :=
  (-1) ^ (S.filter fun j => j < i).card

def cob (A : Finset ι → Pt ι → ZMod d) (S : Finset ι) (p : Pt ι) :=
  ∑ i ∈ S, sign d S i * (A (S.erase i) (step i p) - A (S.erase i) p)

def vol (f : ι → Pt ι → ZMod d) : List ι → Finset ι → Pt ι → ZMod d
  | [] => fun _ _ => 1
  | i :: l => cob (fun T q => f i q * vol f l T q)

theorem sign_survives (d : ℕ) (S : Finset ι) (i : ι) (a : ZMod d) :
    sign d S i * a = 0 ↔ a = 0 := by
  unfold sign
  generalize (S.filter fun j => j < i).card = n
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ, mul_neg_one, neg_mul, neg_eq_zero] using ih

private theorem swap_sign_lt (d : ℕ) (S : Finset ι) {i j : ι} (hi : i ∈ S) (lt : i < j) :
    sign d S i * sign d (S.erase i) j + sign d S j * sign d (S.erase j) i = 0 := by
  have fixed : sign d (S.erase j) i = sign d S i := by
    have out : j ∉ S.filter (fun k => k < i) := fun h => lt.not_gt (Finset.mem_filter.mp h).2
    rw [sign,sign,Finset.filter_erase,Finset.erase_eq_of_notMem out]
  have flipped : sign d S j = -sign d (S.erase i) j := by
    have inside : i ∈ S.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi,lt⟩
    rw [sign,sign,Finset.filter_erase,← Finset.card_erase_add_one inside,pow_succ,mul_neg_one]
  rw [fixed,flipped]
  ring

theorem swap_sign (d : ℕ) (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) :
    sign d S i * sign d (S.erase i) j + sign d S j * sign d (S.erase j) i = 0 := by
  rcases ne.lt_or_gt with lt|gt
  · exact swap_sign_lt d S hi lt
  rw [add_comm]
  exact swap_sign_lt d S hj gt

/-- Each pair of distinct directions contributes equal mixed differences
with opposite signs in the two orders of erasure. -/
theorem cob_cob (A : Finset ι → Pt ι → ZMod d) (S : Finset ι) (p : Pt ι) :
    cob (cob A) S p = 0 := by
  let B (i j : ι) :=
    (A ((S.erase i).erase j) (step j (step i p)) - A ((S.erase i).erase j) (step i p)) -
    (A ((S.erase i).erase j) (step j p) - A ((S.erase i).erase j) p)
  have sym (i j : ι) : B i j = B j i := by
    unfold B
    rw [Finset.erase_right_comm (a := i) (b := j),step_comm j i]
    ring
  let C (i j : ι) := sign d S i * sign d (S.erase i) j * B i j
  have expand : cob (cob A) S p = ∑ i ∈ S, ∑ j ∈ S.erase i, C i j := by
    simp only [cob,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold C B
    ring
  rw [expand,Finset.sum_sigma' S (fun i => S.erase i) C]
  refine Finset.sum_involution (fun a _ => ⟨a.2,a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    change C i j + C j i = 0
    unfold C
    rw [sym i j,← add_mul,swap_sign d S hi hj ji.symm,zero_mul]
  · rintro ⟨i,j⟩ h _ e
    exact Finset.ne_of_mem_erase (Finset.mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj,Finset.mem_erase.mpr ⟨ji.symm,hi⟩⟩
  · intro _ _
    rfl

theorem cob_vol (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι) (p : Pt ι) :
    cob (vol f l) S p = 0 := by
  cases l with
  | nil => simp [cob,vol]
  | cons i l => exact cob_cob (fun T q => f i q * vol f l T q) S p

/-- At the head of the list only the lower corner and its immediate
neighbors enter the coboundary. -/
theorem vol_zero_head (f : ι → Pt ι → ZMod d) (i : ι) (l : List ι)
    (S : Finset ι) (p : Pt ι) (h : ∀ j ∈ S, f i (step j p) = f i p) :
    vol f (i :: l) S p = 0 := by
  calc
    _ = f i p * cob (vol f l) S p := by
      rw [vol,cob,cob,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj]
      ring
    _ = 0 := by rw [cob_vol,mul_zero]

/-- If any listed coordinate is constant on the vertices of a cube,
the volume on that cube vanishes. The list may have repetitions, and no
cardinality hypothesis on the directions is needed. -/
theorem vol_zero (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι) (p : Pt ι)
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
    rw [lower,upper,mul_zero,mul_zero,sub_zero,mul_zero]

end Tame.Oriented

