module

public import Brackets
public import InitialSlope
public import SlopeIntervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Two coordinate charts suffice for the direction argument. In the second chart the
missing opposite ray is the negative horizontal axis. Countable exceptions may
be specified separately in every chart, including after the first slope is chosen.
-/
namespace Tame.Directions
open Set
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def Opposite (u v : X → ℝ) (m : ℝ) : Prop :=
  ∃ p q, 0 < v p ∧ v q < 0 ∧ u p = m*v p ∧ u q = m*v q

theorem opposite_good (u v : X → ℝ) (cu : Continuous u) (cv : Continuous v)
    (nz : ∀ z, v z = 0 → u z ≠ 0)
    (few : ∀ e p q : X, connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q)
    (varies : ∀ t, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      ∃ z ∈ connectedComponent t, a*u z + b*v z ≠ 0)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*u z + b*v z < 0)
    {B : Set ℝ} (b : B.Countable) {D : ℝ → Set ℝ} (d : ∀ m, (D m).Countable) :
    (∃ m ∉ B, Opposite u v m) ∨
      ∃ m n : ℝ, n ∉ D m ∧ Opposite v (fun z => u z - m*v z) n := by
  have up : ∃ z, 0 < v z := by simpa using sur 0 (-1) (by simp)
  have varies₀ (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, u z ≠ r*v z := by
    obtain ⟨z,hz,h⟩ := varies t 1 (-r) (by simp)
    exact ⟨z,hz,fun e => h (by rw [e]; ring)⟩
  obtain ⟨e,he,hgood⟩ := exists_slope u v cu cv nz varies₀ up b
  let m := u e / v e
  have em : u e = m*v e := (div_eq_iff he.ne').mp rfl
  by_cases h : ∃ q, v q < 0 ∧ u q = m*v q
  · obtain ⟨q,hq,eq⟩ := h
    exact Or.inl ⟨m,hgood,e,q,he,hq,em,eq⟩
  right
  let w := fun z => u z - m*v z
  have cw : Continuous w := cu.sub (continuous_const.mul cv)
  have pos (z) (hz : w z = 0) : 0 < v z := by
    have eq := sub_eq_zero.mp hz
    exact lt_of_le_of_ne (le_of_not_gt (fun l => h ⟨z,l,eq⟩))
      (fun l => nz z l.symm (by rw [eq, ←l, mul_zero]))
  have var' (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, v z ≠ r*w z := by
    obtain ⟨z,hz,hn⟩ := varies t (-r) (1+r*m) (by
      by_cases hr : r = 0 <;> simp [hr])
    refine ⟨z,hz,fun eq => hn ?_⟩
    dsimp [w] at eq
    linear_combination eq
  have cross (r : ℝ) : ∃ z, v z - r*w z < 0 := by
    obtain ⟨z,hz⟩ := sur (-r) (1+r*m) (by by_cases hr : r = 0 <;> simp [hr])
    exact ⟨z,by dsimp [w]; linarith only [hz]⟩
  have lo : ∃ z, w z < 0 := by
    simpa [w, sub_eq_add_neg] using sur 1 (-m) (by simp)
  have hi : ∃ z, 0 < w z := by
    obtain ⟨z,hz⟩ := sur (-1) m (by simp)
    exact ⟨z,by dsimp [w]; linarith only [hz]⟩
  obtain ⟨p,q,hp,hq,eq,good⟩ := opposite_slopes v w cv cw e (sub_eq_zero.mpr em)
    pos (few e) var' cross lo hi (d m)
  exact ⟨m,_,good,p,q,hp,hq,(div_eq_iff hp.ne').mp rfl,(div_eq_iff hq.ne).mp eq.symm⟩

omit [TopologicalSpace X] in
private theorem brackets_at {a b : ℝ} {x y : ℝ → ℝ} {u v : X → ℝ}
    (hit : ∀ p, ∃ t ∈ Icc a b, x t = u p ∧ y t = v p)
    {m : ℝ} (opp : Opposite u v m)
    (br : ∀ t ∈ Icc a b, x t = m*y t →
      (0 < y t → Bracket (Icc a b) y (fun s => x s - m*y s)) ∧
      (y t < 0 → Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s))) :
    Bracket (Icc a b) y (fun s => x s - m*y s) ∧
    Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s) := by
  obtain ⟨p,q,hp,hq,ep,eq⟩ := opp
  obtain ⟨s,hs,xs,ys⟩ := hit p
  obtain ⟨t,ht,xt,yt⟩ := hit q
  exact ⟨(br s hs (by rw [xs,ys,ep])).1 (ys.symm ▸ hp),
    (br t ht (by rw [xt,yt,eq])).2 (yt.symm ▸ hq)⟩

theorem paired_brackets {a b : ℝ} {x y : ℝ → ℝ} {u v : X → ℝ}
    (cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b))
    (cu : Continuous u) (cv : Continuous v)
    (hit : ∀ p, ∃ t ∈ Icc a b, x t = u p ∧ y t = v p)
    (nz : ∀ z, v z = 0 → u z ≠ 0)
    (few : ∀ e p q : X, connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q)
    (varies : ∀ t, ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 →
      ∃ z ∈ connectedComponent t, i*u z + j*v z ≠ 0)
    (sur : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → ∃ z, i*u z + j*v z < 0) :
    ∃ i j k l : ℝ, i*l - j*k ≠ 0 ∧
      Bracket (Icc a b) (fun t => i*x t + j*y t) (fun t => k*x t + l*y t) ∧
      Bracket (Icc a b) (fun t => -(i*x t + j*y t)) (fun t => k*x t + l*y t) := by
  obtain ⟨B,hB,br⟩ := bracket_except cx cy
  choose D hD dr using fun m : ℝ =>
    bracket_except cy (cx.sub (continuousOn_const (c := m) |>.mul cy))
  rcases opposite_good u v cu cv nz few varies sur hB hD with ⟨m,hm,o⟩ | ⟨m,n,hn,o⟩
  · refine ⟨0,1,1,-m,by simp,?_⟩
    simpa only [zero_mul,zero_add,one_mul,neg_mul,sub_eq_add_neg]
      using brackets_at hit o (br m hm)
  · have hit' (p) : ∃ t ∈ Icc a b, y t = v p ∧ x t - m*y t = u p - m*v p := by
      obtain ⟨t,ht,xt,yt⟩ := hit p
      exact ⟨t,ht,yt,by rw [xt,yt]⟩
    have h := brackets_at (x := y) (y := fun t => x t - m*y t) hit' o (dr m n hn)
    refine ⟨1,-m,-n,1+n*m,by ring_nf; simp,?_⟩
    have E : (fun t => -n*x t + (1+n*m)*y t) = (fun t => y t - n*(x t - m*y t)) :=
      by funext t; ring
    rw [E]
    simpa only [one_mul,neg_mul,sub_eq_add_neg] using h

end
end Tame.Directions
