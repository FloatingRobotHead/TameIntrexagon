module

public import Tame.KnotRay

@[expose] public section

/-!
# A uniform Lipschitz bound on the integer grid

A closed unit cell contains both its endpoints, so one can add
bounds across the common endpoint of each successive pair of cells.
-/
namespace Tame
open Set
noncomputable section

theorem grid_lip (f : ℝ → Space) (C : ℝ)
    (bound : ∀ i : ℤ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (f (i+s)) (f (i+t)) ≤ C * |s-t|)
    (x y : ℝ) : dist (f x) (f y) ≤ C * |x-y| := by
  have cell (i : ℤ) (a b : ℝ) (ha : (i : ℝ) ≤ a) (hab : a ≤ b)
      (hb : b ≤ (i : ℝ) + 1) : dist (f a) (f b) ≤ C * (b-a) := by
    have h := bound i (a - i) ⟨sub_nonneg.mpr ha, by linarith⟩
      (b - i) ⟨sub_nonneg.mpr (ha.trans hab), by linarith⟩
    rwa [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right,
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at h
  have ordered (a b : ℝ) (hab : a ≤ b) : dist (f a) (f b) ≤ C * (b-a) := by
    have step (j : ℤ) (hj : ⌊a⌋ ≤ j) :
        ∀ z : ℝ, (j : ℝ) ≤ z → z ≤ (j : ℝ) + 1 → a ≤ z →
          dist (f a) (f z) ≤ C * (z-a) := by
      induction j, hj using Int.leInduction with
      | base =>
        intro z _ hz az
        exact cell ⌊a⌋ a z (Int.floor_le a) az hz
      | succ j hj ih =>
        intro z lo hi _
        have ja : a ≤ (j : ℝ) + 1 :=
          (Int.lt_floor_add_one a).le.trans (by exact_mod_cast add_le_add_left hj 1)
        have first := ih ((j : ℝ)+1) (by linarith) le_rfl ja
        have last := cell (j+1) (((j+1 : ℤ) : ℝ)) z le_rfl lo hi
        rw [Int.cast_add,Int.cast_one] at last
        refine (dist_triangle _ _ _).trans ((add_le_add first last).trans ?_)
        rw [← mul_add]
        exact le_of_eq (congrArg (C * ·) (by linarith))
    exact step ⌊b⌋ (Int.floor_mono hab) b (Int.floor_le b) (Int.lt_floor_add_one b).le hab
  rcases le_total x y with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
    exact ordered x y le
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr le)]
  exact ordered y x le

end
end Tame
