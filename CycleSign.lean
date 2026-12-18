module
public import Mathlib.Data.Real.Basic

/-!
# Orienting segments by a crossing sign

Each segment has a unique direction with positive sign. Opposite
outgoing signs at each junction imply that two segments cannot
both start there or both end there. A sign-reversing map therefore
interchanges initial and final endpoints of its matched segments.
-/
@[expose] public section
namespace WeakSakuma
open Function

theorem cycle_sign {J X : Type} (a b : J → X) (f : X → X) (sign : J → X → X → ℝ)
    (flip : ∀ i, ∃ j,
      ((f (a i) = a j ∧ f (b i) = b j) ∨ (f (a i) = b j ∧ f (b i) = a j)) ∧
      ∀ x y, sign j (f x) (f y) = -sign i x y)
    (nonzero : ∀ i, sign i (a i) (b i) ≠ 0)
    (neg : ∀ i x y, sign i x y = -sign i y x)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      ((x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)) →
      ((x = a j ∧ z = b j) ∨ (x = b j ∧ z = a j)) →
      sign i x y * sign j x z < 0) :
    ∃ A B : J → X,
      (∀ i, (A i = a i ∧ B i = b i) ∨ (A i = b i ∧ B i = a i)) ∧
      Injective A ∧ Injective B ∧ (∀ i, ∃ j, f (A i) = B j ∧ f (B i) = A j) := by
  have orient (i : J) : ∃ x y,
      ((x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)) ∧ 0 < sign i x y := by
    rcases lt_or_gt_of_ne (nonzero i) with h|h
    · exact ⟨b i,a i,.inr ⟨rfl,rfl⟩,by rw [neg]; exact neg_pos.mpr h⟩
    · exact ⟨a i,b i,.inl ⟨rfl,rfl⟩,h⟩
  choose A B ab pos using orient
  have ba (i) : (B i = a i ∧ A i = b i) ∨ (B i = b i ∧ A i = a i) := by
    rcases ab i with h|h
    · exact .inr h.symm
    · exact .inl h.symm
  refine ⟨A,B,ab,?_,?_,?_⟩
  · intro i j e
    by_contra ne
    have bad := adj i j ne (A i) (B i) (B j) (ab i) (by rw [e]; exact ab j)
    exact (mul_pos (pos i) (show 0 < sign j (A i) (B j) by rw [e]; exact pos j)).not_ge bad.le
  · intro i j e
    by_contra ne
    have bad := adj i j ne (B i) (A i) (A j) (ba i) (by rw [e]; exact ba j)
    rw [neg i,neg j,neg_mul_neg] at bad
    exact (mul_pos (pos i) (show 0 < sign j (A j) (B i) by rw [e]; exact pos j)).not_ge bad.le
  · intro i
    obtain ⟨j,hj,swap⟩ := flip i
    refine ⟨j,?_⟩
    have cases' : (f (A i) = A j ∧ f (B i) = B j) ∨
        (f (A i) = B j ∧ f (B i) = A j) := by
      rcases ab i with ⟨p,q⟩|⟨p,q⟩ <;> rcases ab j with ⟨r,s⟩|⟨r,s⟩ <;>
        rcases hj with ⟨u,v⟩|⟨u,v⟩ <;> simp [p,q,r,s,u,v]
    apply cases'.resolve_left
    rintro ⟨e,h⟩
    have bad : sign j (f (A i)) (f (B i)) < 0 := by rw [swap]; exact neg_neg_of_pos (pos i)
    rw [e,h] at bad
    exact (pos j).not_ge bad.le

end WeakSakuma
end
