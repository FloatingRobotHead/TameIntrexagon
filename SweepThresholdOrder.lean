module

public import SweepFiber

@[expose] public section

/-!
# The six lifted times of an alternating pair

Place the fixed positive endpoint in the turn of the *last* record.
This avoids comparing representatives at the frame seam. In either
traversal the resulting cyclic order is A, V, the two rear vertices,
the later mixed hit G, and the fixed endpoint P.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

theorem FixedArm.later_lift (arm : FixedArm A E rev x y) (ht : t ∈ Ioo x y)
    {a b q : ℝ} (hi : point K rev a ∈ A.I) (hj : point K rev b ∈ A.J)
    (hq : q ∈ Ioo a b) (width : b < a + 1)
    (loc : point K rev q ∈ A.J ∪ point K rev '' Icc t y)
    (ne : point K rev q ≠ point K rev t) :
    ∃ v ∈ Ioo a q, point K rev v = point K rev t := by
  obtain ⟨j,sx,_,front,_⟩ := arm.enclose hi hj (hq.1.trans hq.2) width
  have shift : point K rev (q + j) = point K rev q := curve_shift K rev q j
  have lt : t < q + j := by
    by_contra! le
    have atJ : point K rev (q + j) ∈ A.J ∪ point K rev '' Icc t y := shift.symm ▸ loc
    rcases le_or_gt (q + j) x with l|l
    · have head : point K rev (q + j) ∈ A.I := front _ ⟨add_le_add_left hq.1.le _,l⟩
      rcases atJ with right|⟨u,hu,eq⟩
      · exact A.pin.left.outside A.pin.right arm.distinct head right
      rw [← eq] at head
      rcases hu.2.eq_or_lt with e|e
      · subst u
        exact A.pin.left.outside A.pin.right arm.distinct head arm.last
      exact (arm.outside u ⟨ht.1.trans_le hu.1,e⟩).1 head
    rcases atJ with right|⟨u,hu,eq⟩
    · exact (arm.outside _ ⟨l,le.trans_lt ht.2⟩).2 right
    have eq' := arm.injective ⟨ht.1.le.trans hu.1,hu.2⟩ ⟨l.le,le.trans ht.2.le⟩ eq
    have same := le_antisymm le (hu.1.trans_eq eq')
    exact ne (shift.symm.trans (congrArg _ same))
  refine ⟨t-j,⟨by linarith only [sx,ht.1],by linarith only [lt]⟩,?_⟩
  exact (curve_shift K rev (t-j) j).symm.trans (congrArg (point K rev) (sub_add_cancel _ _))

namespace Sweep
variable {p z : (A.test m n k).S}

theorem Alternating.ordered_normal (a : Alternating A E rev t y p z)
    (h : Persistent A E rev x y s t) :
    ∃ u : Fin 6 → ℝ,
      (if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1) ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = ((A.test m n k).base z).val (if rev then 2 else 3) ∧
      K.curve (u 3) = ((A.test m n k).base z).val (if rev then 3 else 2) ∧
      K.curve (u 4) = A.hitPoint rev z ∧
      K.curve (u 5) = point K rev t ∧
      u 0 = A.clock6 z 0 + (if rev then 0 else 1) ∧
      u 1 = A.clock6 z (if rev then 2 else 5) ∧
      u 2 = A.clock6 z (if rev then 3 else 4) ∧
      u 3 = A.clock6 z (if rev then 4 else 3) ∧
      u 4 = A.clock6 z (if rev then 5 else 2) := by
  have ht : t ∈ Ioo x y := ⟨h.interior.1.trans_le h.interior.2.1,h.interior.2.2⟩
  obtain ⟨first,_,left,right⟩ := A.pin.ends _ _ a.last
  let w := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono w := fit.order
  have h₀ := ord (show (0 : Fin 6) < 2 by decide)
  have h₂ := ord (show (2 : Fin 6) < 3 by decide)
  have h₃ := ord (show (3 : Fin 6) < 4 by decide)
  have h₄ := ord (show (4 : Fin 6) < 5 by decide)
  have h₅ : w 5 < w 0 + 1 := fit.width
  cases rev
  · obtain ⟨v,hv,eq⟩ := h.arm.later_lift ht (a := w 0) (b := w 3) (q := w 2)
      first left ⟨h₀,h₂⟩ (h₃.trans (h₄.trans h₅)) a.location a.distinct
    let u : Fin 6 → ℝ := ![w 0 + 1,w 5,w 4,w 3,w 2,v]
    have anti : StrictAnti u := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i <;> simp [u,h₅,h₄,h₃,h₂,hv.2]
    exact ⟨u,⟨anti,add_lt_add_left hv.1 1⟩,K.periodic _,rfl,rfl,rfl,rfl,eq,rfl,rfl,rfl,rfl,rfl⟩
  have hi : point K true (-(w 0 + 1)) ∈ A.I := by
    change K.curve (- -(w 0 + 1)) ∈ A.I
    rw [neg_neg,K.periodic]
    exact first
  have hj : point K true (-(w 4)) ∈ A.J := by
    change K.curve (- -(w 4)) ∈ A.J
    rw [neg_neg]
    exact right
  have eg : point K true (-(w 5)) = A.hitPoint true z := by
    change K.curve (- -(w 5)) = K.curve (w 5)
    rw [neg_neg]
  obtain ⟨v,hv,eq⟩ := h.arm.later_lift ht hi hj (q := -(w 5))
    ⟨neg_lt_neg h₅,neg_lt_neg h₄⟩ (by linarith only [h₀,h₂,h₃])
    (by rw [eg]; exact a.location) (by rw [eg]; exact a.distinct)
  let u : Fin 6 → ℝ := ![w 0,w 2,w 3,w 4,w 5,-v]
  have h₆ : w 5 < -v := by linarith only [hv.2]
  have mono : StrictMono u := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [u,h₀,h₂,h₃,h₄,h₆]
  have endlt : -v < w 0 + 1 := by linarith only [hv.1]
  exact ⟨u,⟨mono,endlt⟩,rfl,rfl,rfl,rfl,rfl,eq,(add_zero _).symm,rfl,rfl,rfl,rfl⟩

theorem Alternating.ordered (a : Alternating A E rev t y p z)
    (h : Persistent A E rev x y s t) :
    ∃ u : Fin 6 → ℝ,
      (if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1) ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = ((A.test m n k).base z).val (if rev then 2 else 3) ∧
      K.curve (u 3) = ((A.test m n k).base z).val (if rev then 3 else 2) ∧
      K.curve (u 4) = A.hitPoint rev z ∧
      K.curve (u 5) = point K rev t := by
  obtain ⟨u,ord,c,q,w,g,d,b,_⟩ := a.ordered_normal h
  exact ⟨u,ord,c,q,w,g,d,b⟩

end Sweep
end
end Tame.Ray.Box.Mixed
