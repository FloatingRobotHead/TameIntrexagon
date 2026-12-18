module

public import Tame.GridFace
public import Tame.GridSum

@[expose] public section

/-!
# A cubical degree calculation for a seam and any number of walls

Work modulo two. The boundary terms on any ordinary face vanish if the
tail includes its normal color. On the remaining pair of faces the first
color gives a jump of one. Removing one coordinate at a time leaves a
single point.
-/
namespace Tame.Grid
open Function
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ℕ}
variable {f : ι → Pt ι → ZMod 2} {l : List ι} {i : ι}

omit [Fintype ι] in
private lemma wall_zero (walls : Walls N f l) {j : ι} (hj : j ∈ l)
    {T : Finset ι} (out : j ∉ T) (p : Pt ι) (n : ℕ) (face : n = 0 ∨ n = N) :
    vol f l T (update p j n) = 0 := by
  apply vol_zero f l T _ hj
  intro q _ same
  have eq : q j = n := (same j out).trans (update_self _ _ _)
  rcases face with e|e
  · rw [(walls j hj q).1 (eq.trans e),(walls j hj _).1 ((update_self _ _ _).trans e)]
  · rw [(walls j hj q).2 (eq.trans e),(walls j hj _).2 ((update_self _ _ _).trans e)]

private lemma peel (hi : i ∉ l) (walls : Walls N f l)
    (jump : ∀ p : Pt ι, f i (update p i N) * vol f l l.toFinset (update p i N) -
        f i (update p i 0) * vol f l l.toFinset (update p i 0) =
        vol f l l.toFinset (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) =
      total N l.toFinset (vol f l l.toFinset) := by
  have out : i ∉ l.toFinset := by simpa using hi
  rw [vol,stokes,Finset.sum_eq_single_of_mem i (by simp)]
  · rw [List.toFinset_cons,Finset.erase_insert out]
    apply total_congr_on
    intro p _ off
    rw [jump p,← off i out,update_eq_self]
  · intro j hj ji
    have mem : j ∈ l := by simpa [ji] using hj
    let T := (i::l).toFinset.erase j
    have outj : j ∉ T := Finset.notMem_erase j _
    change total N T _ = 0
    rw [← total_zero N T]
    apply total_congr
    intro p
    rw [wall_zero walls mem outj p N (Or.inr rfl),wall_zero walls mem outj p 0 (Or.inl rfl)]
    simp

theorem degree_one (nd : l.Nodup) (walls : Walls N f l) :
    total N l.toFinset (vol f l l.toFinset) = 1 := by
  induction l with
  | nil => simp [vol]
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have rest : Walls N f l := fun j hj => walls j (List.mem_cons_of_mem i hj)
    refine (peel out rest ?_).trans (ih nd rest)
    intro p
    rw [(walls i (by simp) _).2 (update_self _ _ _),
      (walls i (by simp) _).1 (update_self _ _ _),zero_mul,one_mul,zero_sub]
    exact neg_eq_iff_add_eq_zero.mpr (ZModModule.add_self _)

theorem seam_degree (nd : l.Nodup) (out : i ∉ l) (walls : Walls N f l)
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j ∈ l, ∀ p, f j (update p i N) = f j (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) = 1 := by
  refine (peel out walls ?_).trans (degree_one nd walls)
  intro p
  rw [vol_faces f l l.toFinset p (by simpa using out) period,jump p,add_mul,one_mul,
    add_sub_cancel_left]

/-- Local constancy of at least one color per cell contradicts a jump by
one on the seam and the prescribed colors on the remaining faces. -/
theorem grid_impossible (i : ι)
    (walls : ∀ j, j ≠ i → ∀ p : Pt ι, (p j = 0 → f j p = 1) ∧ (p j = N → f j p = 0))
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j, j ≠ i → ∀ p, f j (update p i N) = f j (update p i 0))
    (cells : ∀ p : Pt ι, ∃ j, ∀ q : Pt ι, (∀ a, p a ≤ q a ∧ q a ≤ p a + 1) →
        f j q = f j p) : False := by
  let l := (Finset.univ.erase i).toList
  have mem (j) : j ∈ l ↔ j ≠ i := by simp [l]
  have wh : Walls N f l := fun j hj => walls j ((mem j).mp hj)
  have deg := seam_degree (i := i) (Finset.nodup_toList _) (by simp) wh jump
    (fun j hj => period j ((mem j).mp hj))
  let S := (i::l).toFinset
  have full (a) : a ∈ i::l := List.mem_cons.mpr ((eq_or_ne a i).imp_right (mem a).mpr)
  have zero : total N S (vol f (i::l) S) = 0 := by
    rw [← total_zero N S]
    apply total_congr
    intro p
    obtain ⟨j,hj⟩ := cells p
    apply vol_zero f _ S p (full j)
    intro q hq _
    exact hj q fun a => hq a (List.mem_toFinset.mpr (full a))
  exact one_ne_zero (deg.symm.trans zero)

end Tame.Grid
