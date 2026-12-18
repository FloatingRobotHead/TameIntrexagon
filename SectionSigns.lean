module

public import ArrayEnds

@[expose] public section

/-!
# The forced sections for a supporting plane

An orientation with nonnegative height excludes every negative
displacement. The two opposite choices of station displacements then
force a contact on either side of the middle pair in model order.
-/
namespace Tame.Ray.Box
open Set
variable {K : Knot} {P : Set Space} {E : PlaneEquation P} {a : ℝ}

private theorem no_negative (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d))
    (D : ConeTest K) (z : D.S) (k : Fin 6) :
    ¬ D.side E.H E.d z.val k (-a) := by
  intro h
  obtain ⟨x,_,hx⟩ := mem_closure_iff.mp h univ isOpen_univ (mem_univ _)
  change 0 < -a * (E.H (K.curve x) - E.d) at hx
  rw [neg_mul,neg_pos] at hx
  exact hx.not_ge (side x)

private theorem middle (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d))
    (D : ConeTest K) (z : D.S) (k : Fin 6)
    (h : D.side E.H E.d z.val k (a * Model.orient k)) : k = 2 ∨ k = 3 := by
  by_contra out
  rw [Model.orient,if_neg out,mul_neg_one] at h
  exact no_negative side D z k h

private theorem outer (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d))
    (D : ConeTest K) (z : D.S) (k : Fin 6)
    (h : D.side E.H E.d z.val k (-a * Model.orient k)) : ¬ (k = 2 ∨ k = 3) := by
  intro mid
  rw [Model.orient,if_pos mid,mul_one] at h
  exact no_negative side D z k h

theorem one_sided_late (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d))
    (D : ConeTest K) {b : D.B} (op : D.Opposite b E) (ha : a ≠ 0) :
    ∃ z : D.S, D.base z ∈ connectedComponent b ∧ ∃ i j : Fin 6,
      (i = 2 ∨ i = 3) ∧ (j = 4 ∨ j = 5) ∧ K.curve (D.time z.val i) ∈ K.activeImage P ∧
      K.curve (D.time z.val j) ∈ K.activeImage P := by
  obtain ⟨z,hz,i,j,lt,hi,hj,ai,aj⟩ := op a ha
  have mid := middle side D z i hi
  have out := outer side D z j hj
  exact ⟨z,hz,i,j,mid,by omega,ai,aj⟩

theorem one_sided_early (side : ∀ s : ℝ, 0 ≤ a * (E.H (K.curve s) - E.d))
    (D : ConeTest K) {b : D.B} (op : D.Opposite b E) (ha : a ≠ 0) :
    ∃ z : D.S, D.base z ∈ connectedComponent b ∧ ∃ i j : Fin 6,
      (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ K.curve (D.time z.val i) ∈ K.activeImage P ∧
      K.curve (D.time z.val j) ∈ K.activeImage P := by
  obtain ⟨z,hz,i,j,lt,hi,hj,ai,aj⟩ := op (-a) (neg_ne_zero.mpr ha)
  rw [neg_neg] at hj
  have out := outer side D z i hi
  have mid := middle side D z j hj
  exact ⟨z,hz,i,j,by omega,mid,ai,aj⟩

end Tame.Ray.Box
