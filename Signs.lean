module

public import Cuts

@[expose] public section
namespace Tame.Hull
/-! The two heights p and q are positive multiples of the heights of the
intersections on WZ and UV. The two additional weighted sums lie on AU and ZD. -/
private theorem pick {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 < a*x+b*y) : 0 < x ∨ 0 < y := by
  by_contra! h
  exact p.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h.1)
    (mul_nonpos_of_nonneg_of_nonpos hb.le h.2))

private theorem pickWeak {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 ≤ a*x+b*y) : 0 ≤ x ∨ 0 ≤ y := by
  by_contra! h
  exact p.not_gt (add_neg (mul_neg_of_pos_of_neg ha h.1) (mul_neg_of_pos_of_neg hb h.2))

private theorem blocks {h : Fin 6 → ℝ}
    (a : 0 < h 0 ∨ 0 < h 1) (b : h 1 ≤ 0 ∨ h 2 ≤ 0)
    (c : 0 ≤ h 3 ∨ 0 ≤ h 4) (d : h 4 < 0 ∨ h 5 < 0)
    (strong : (h 1 < 0 ∨ h 2 < 0) ∨ (0 < h 3 ∨ 0 < h 4)) : Good h := by
  rcases strong with b'|c'
  · rcases a with a|a <;> rcases b' with b'|b' <;> rcases c with c|c <;> rcases d with d|d
    all_goals
      first | exact False.elim (lt_asymm a b') | exact False.elim (d.not_ge c) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inr (Or.inl ⟨a.le,b',c,d⟩)⟩ <;> decide
  · rcases a with a|a <;> rcases b with b|b <;> rcases c' with c'|c' <;> rcases d with d|d
    all_goals
      first | exact False.elim (a.not_ge b) | exact False.elim (lt_asymm c' d) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inl ⟨a,b,c',d.le⟩⟩ <;> decide

private theorem negGood {h : Fin 6 → ℝ} (g : Good (fun i => -h i)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  refine ⟨i,j,k,l,a,b,c,?_⟩
  simp only [Wave,neg_pos,neg_nonneg,neg_neg_iff_pos,neg_nonpos] at w
  unfold Wave
  tauto

private theorem combine {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (hp : 0 ≤ p) (hq : q ≤ 0) (diff : 0 < p ∨ q < 0) : Good h := by
  have pos : 0 < m*p-n*q ∧ s*q-t*p < 0 := by
    rcases diff with pos|neg
    · exact ⟨sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hn.le hq).trans_lt (mul_pos hm pos)),
        sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs.le hq).trans_lt (mul_pos ht pos))⟩
    exact ⟨sub_pos.mpr ((mul_neg_of_pos_of_neg hn neg).trans_le (mul_nonneg hm.le hp)),
      sub_neg.mpr ((mul_neg_of_pos_of_neg hs neg).trans_le (mul_nonneg ht.le hp))⟩
  apply blocks (pick ha hc (e.symm ▸ pos.1 : 0 < a*h 0+c*h 1))
  · by_contra! bad
    linarith [mul_pos hu bad.1,mul_pos hb bad.2]
  · exact pickWeak hw hz (g.symm ▸ hp)
  · by_contra! bad
    linarith [mul_nonneg hr.le bad.1,mul_nonneg hw.le bad.2]
  · rcases diff with pos|neg
    · exact Or.inr (pick hw hz (g.symm ▸ pos))
    left
    by_contra! bad
    linarith [mul_nonneg hu.le bad.1,mul_nonneg hb.le bad.2]

private theorem three {a b c d x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (e : a*x+b*y = 0) (f : c*y+d*z = 0) :
    (0 < x ∧ y < 0 ∧ 0 < z) ∨ (x < 0 ∧ 0 < y ∧ z < 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) := by
  rcases lt_trichotomy y 0 with neg|eq|pos
  · exact Or.inl ⟨pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hb neg] : 0 < a*x)
      ha.le,neg,pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hc neg] : 0 < d*z) hd.le⟩
  · subst y
    simp [ha.ne',hd.ne'] at e f
    exact Or.inr (Or.inr ⟨e,rfl,f⟩)
  refine Or.inr (Or.inl ⟨?_,pos,?_⟩)
  · by_contra! h
    linarith [mul_nonneg ha.le h,mul_pos hb pos]
  · by_contra! h
    linarith [mul_nonneg hd.le h,mul_pos hc pos]

theorem signs {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (nonzero : (∀ i, h i = 0) → False) (opp : p*q ≤ 0) : Good h := by
  by_cases diff : p ≠ 0 ∨ q ≠ 0
  · have split : (0 ≤ p ∧ q ≤ 0 ∧ (0 < p ∨ q < 0)) ∨
        (p ≤ 0 ∧ 0 ≤ q ∧ (p < 0 ∨ 0 < q)) := by
      rcases mul_nonpos_iff.mp opp with h|h <;> grind
    rcases split with ⟨hp,hq,o⟩|⟨hp,hq,o⟩
    · exact combine ha hb hc hu hw hz hr hs hm hn ht e f g k hp hq o
    apply negGood
    apply combine (p := -p) (q := -q) ha hb hc hu hw hz hr hs hm hn ht
    · linarith
    · linarith
    · linarith
    · linarith
    · exact neg_nonneg.mpr hp
    · exact neg_nonpos.mpr hq
    · simpa using o
  push Not at diff
  rw [diff.1,diff.2,mul_zero,mul_zero,sub_zero] at e k
  rw [diff.2] at f
  rw [diff.1] at g
  rcases three ha hc hu hb e f with ⟨A,U,V⟩|⟨A,U,V⟩|⟨A,U,V⟩ <;>
    rcases three hw hz hr hw g k with ⟨W,Z,D⟩|⟨W,Z,D⟩|⟨W,Z,D⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,Z.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.le⟩))⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,Z.le⟩))⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.ge⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr ⟨A.le,W,Z.le,D⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inl ⟨A.ge,W,Z.le,D⟩)⟩
  · apply False.elim
    apply nonzero
    intro i
    fin_cases i <;> assumption
end Tame.Hull
