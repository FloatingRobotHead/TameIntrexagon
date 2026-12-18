module

public import FinalSigns
public import SignMixedPartner
public import ArmBoundary

@[expose] public section

/-!
# Two forced contacts on the mixed arm

One request uses positive weights decaying with station. The other uses
constant opposite entries. Both must read the same arm first. They may
select different records. At the nearer hit the former forces a negative
departure and the latter a positive one. In either case the partner
can have only positive angular sign.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}

structure MixedContact (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (a : ℝ) (p : Fin 5 → ℝ) (j : Fin 6) : Prop where
  sample : FiveSample K A.I A.J E rev p 0 j a 1
  leaves : ∃ᶠ x in 𝓝 (p 1), 0 < -a * (E.H (K.curve x) - E.d)
  partner : ∃ᶠ x in 𝓝 (p (slot j)), 0 < Model.orient j * (E.H (K.curve x) - E.d)
  only : ∀ᶠ x in 𝓝 (p (slot j)), 0 ≤ Model.orient j * (E.H (K.curve x) - E.d)
  before : 0 < a → ∀ x ∈ uIoo (p 0) (p 1), E.H (K.curve x) ≤ E.d
  after : a < 0 → ∀ x ∈ uIoo (p 1) (p 2), E.d ≤ E.H (K.curve x)
  gap : ArmBoundary K A.I A.J E.flip E (p 0) (p 2)

namespace MixedEnds
variable (mix : MixedEnds A E rev)

theorem boundary {x y : ℝ} (hx : K.curve x ∈ A.I) (hy : K.curve y ∈ A.J)
    (turn : if rev then y < x ∧ x < y+1 else x < y ∧ y < x+1)
    (h : MixedEnds A E rev) : ArmBoundary K A.I A.J E.flip E x y := by
  apply arm_boundary (listed_closed A.pin.listed) E.flip E A.pin.left A.pin.right
    h.distinct rev _ (h.final_only rev) hx hy turn
  simpa only [PlaneEquation.flip,neg_neg] using h.initial_only

include mix in
theorem contact {a : ℝ} (ha : a ≠ 0) {i j : Fin 6} {p : Fin 5 → ℝ}
    (s : FiveSample K A.I A.J E rev p i j a (if i = 0 then 1 else -a))
    (no : ¬ HasTrefoilHexagon K) : MixedContact A E rev a p j := by
  have outside := A.pin.left.outside A.pin.right mix.distinct s.first
  have away := A.pin.right.outside A.pin.left mix.distinct.symm s.last
  have pos := (mix.final rev _ _ _ s.turn outside s.last).1
  have back : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
    cases rev <;> exact s.turn
  obtain ⟨u,hu,neg⟩ := (mix.initial _ _ _ back away s.first).1
  rw [uIoo_comm] at hu
  have left : E.H (K.curve u) < E.d := neg_lt_neg_iff.mp neg
  obtain ⟨eq,q,r,before,after⟩ := sign_mixed ha s.lt s.front s.rear s.si
    (by simpa only [ite_mul,one_mul] using s.sj) no s.order s.approx pos ⟨u,hu,left⟩
  subst i
  have turn : if rev then p 2 < p 0 ∧ p 0 < p 2 + 1 else p 0 < p 2 ∧ p 2 < p 0 + 1 := by
    have t := s.turn
    cases rev <;> exact ⟨t.1.trans t.2.1,t.2.2⟩
  refine ⟨s,q,r,?_,before,after,mix.boundary s.first s.last turn⟩
  have side : (∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d) ∨
      (∃ᶠ x in 𝓝 (p 1), E.d < E.H (K.curve x)) := by
    rcases ha.lt_or_gt with h|h
    · exact Or.inr (q.mono fun x hx => sub_pos.mp (pos_of_mul_pos_right hx (neg_nonneg.mpr h.le)))
    · exact Or.inl (q.mono fun x hx => sub_neg.mp (neg_of_mul_pos_right hx (neg_nonpos.mpr h.le)))
  by_contra bad
  apply mixed_partner_exclude s.lt side _ no s.order s.approx mix.initial (mix.final rev)
    s.turn s.first s.last outside away
  simpa only [neg_mul,neg_pos,Filter.Frequently,not_lt] using bad

include mix in
theorem negative (no : ¬ HasTrefoilHexagon K) {m : ℕ} (ready : A.Ready m) (n : ℕ) :
    ∃ p j, MixedContact A E rev 1 p j := by
  obtain ⟨v,p,i,j,s⟩ := ready.axis n E
  have eq : v = rev := by
    by_contra h
    have e : (!v) = rev := by cases v <;> cases rev <;> simp_all only [Bool.not_true,
      Bool.not_false,Bool.false_eq_true,not_true_eq_false]
    exact s.block_start no (A.pin.right.outside A.pin.left mix.distinct.symm s.last)
      (e.symm ▸ mix.other)
  subst v
  exact ⟨p,j,mix.contact one_ne_zero s no⟩

include mix in
theorem positive (no : ¬ HasTrefoilHexagon K) {m : ℕ} (ready : A.Ready m) (n : ℕ) :
    ∃ p j, MixedContact A E rev (-1) p j := by
  obtain ⟨v,p,i,j,s⟩ := ready.opposite n E (if rev then 1 else -1) (by split <;> norm_num)
  have out := A.pin.left.outside A.pin.right mix.distinct s.first
  have eq : v = rev := by
    by_contra h
    have z : FiveSample K A.I A.J E v p i j 1 (-1) := by
      cases v <;> cases rev <;> first | exact (h rfl).elim | simpa using s
    exact z.block_end no out (mix.final v)
  subst v
  refine ⟨p,j,mix.contact (neg_ne_zero.mpr one_ne_zero) (i := i) ?_ no⟩
  cases rev <;> simpa using s

end MixedEnds
end
end Tame.Ray.Box
