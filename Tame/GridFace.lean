module

public import Tame.Cubical

@[expose] public section

/-!
# The two faces of a periodic cube

The first coordinate will be the direction around the annulus. Restricting
a cochain in the other directions to the front or back gives equal values
whenever the individual functions agree there.
-/
namespace Tame.Grid
open Function
variable {ι : Type} [DecidableEq ι]

lemma step_update {i j : ι} (ne : j ≠ i) (p : Pt ι) (n : ℕ) :
    step j (update p i n) = update (step j p) i n := by
  funext a
  by_cases ai : a = i
  · subst a
    simp [step, ne.symm]
  by_cases aj : a = j
  · subst a
    simp [step,ne]
  simp [step,ai,aj]

theorem vol_faces (f : ι → Pt ι → ZMod 2) (l : List ι) (S : Finset ι)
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
def Walls (N : ℕ) (f : ι → Pt ι → ZMod 2) (l : List ι) : Prop :=
  ∀ i ∈ l, ∀ p : Pt ι, (p i = 0 → f i p = 1) ∧ (p i = N → f i p = 0)

end Tame.Grid
