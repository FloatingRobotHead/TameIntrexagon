module

public import SignAxis

@[expose] public section

/-!
# The two requests on the arm with both marker signs

Read the nearer hit Q first. The far coordinate of the requested
displacement is positive. The near coordinate has the sign of a.
The sign hypothesis on the second column encodes the two cases of
Cramer's rule, near the first axis and across that axis.

A pair missing Q would trigger the paired marker test with one of
the two available marker signs. The sign of Q then determines an
interval free of markers of the opposite sign.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    {p : Fin 5 → ℝ} {i j : Fin 6} {a : ℝ}

private theorem reverse_approx {r s : Fin 5}
    (ap : ∀ M, H M ≠ d → Approximable K H d M p r s) :
    ∀ M, (-H) M ≠ -d → Approximable K (-H) (-d) M p r s := by
  intro M off U hu
  obtain ⟨v,hv,vi,vj,plane,strict⟩ := ap M (fun h => off (congrArg Neg.neg h)) U hu
  exact ⟨v,hv,vi,vj,fun b => congrArg Neg.neg (plane b),strict⟩

private theorem mixed_zero
    (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < Model.orient i * (H (K.curve x) - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < -Model.orient j * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p (slot i) (slot j))
    (positive : ∃ m ∈ uIoo (p 0) (p 2), d < H (K.curve m))
    (negative : ∃ m ∈ uIoo (p 0) (p 2), H (K.curve m) < d) :
    i = 0 := by
  rcases sign_table (h := fun x => H (K.curve x)) (p := p) (d := d) ij na nw si sj with
    ⟨eq,_⟩ | pair | ⟨_,pair⟩
  · exact eq
  · obtain ⟨m,hm,pos⟩ := positive
    exact (exclude_paired no ord (ap _ pos.ne') m hm pos pair).elim
  · obtain ⟨m,hm,neg⟩ := negative
    have h : -d < (-H) (K.curve m) := neg_lt_neg neg
    exact (exclude_paired no ord (reverse_approx ap _ h.ne') m hm h pair).elim

private theorem force_zero
    (ha : a ≠ 0) (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < (a * Model.orient i) * (H (K.curve x) - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)),
      0 < (if i = 0 then Model.orient j else -a * Model.orient j) * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p (slot i) (slot j))
    (positive : ∃ m ∈ uIoo (p 0) (p 2), d < H (K.curve m))
    (negative : ∃ m ∈ uIoo (p 0) (p 2), H (K.curve m) < d) :
    i = 0 := by
  by_cases ei : i = 0
  · exact ei
  simp only [if_neg ei] at sj
  rcases ha.lt_or_gt with neg | pos
  · refine mixed_zero ij na nw ?_ ?_ no ord (reverse_approx ap) ?_ ?_
    · refine si.mono fun x hx => ?_
      rw [mul_assoc] at hx
      change 0 < Model.orient i * (-H (K.curve x) - -d)
      linarith only [neg_of_mul_pos_right hx neg.le]
    · refine sj.mono fun x hx => ?_
      rw [mul_assoc] at hx
      change 0 < -Model.orient j * (-H (K.curve x) - -d)
      linarith only [pos_of_mul_pos_right hx (neg_nonneg.mpr neg.le)]
    · obtain ⟨m,hm,h⟩ := negative
      exact ⟨m,hm,neg_lt_neg h⟩
    · obtain ⟨m,hm,h⟩ := positive
      exact ⟨m,hm,neg_lt_neg h⟩
  · refine mixed_zero ij na nw ?_ ?_ no ord ap positive negative
    · refine si.mono fun x hx => ?_
      rw [mul_assoc] at hx
      exact pos_of_mul_pos_right hx pos.le
    · refine sj.mono fun x hx => ?_
      rw [neg_mul,← mul_neg,mul_assoc] at hx
      exact pos_of_mul_pos_right hx pos.le

theorem sign_mixed
    (ha : a ≠ 0) (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < (a * Model.orient i) * (H (K.curve x) - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)),
      0 < (if i = 0 then Model.orient j else -a * Model.orient j) * (H (K.curve x) - d))
    (no : ¬ HasTrefoilHexagon K) (ord : FiveOrder p)
    (ap : ∀ M, H M ≠ d → Approximable K H d M p (slot i) (slot j))
    (positive : ∃ m ∈ uIoo (p 0) (p 2), d < H (K.curve m))
    (negative : ∃ m ∈ uIoo (p 0) (p 2), H (K.curve m) < d) :
    i = 0 ∧
    (∃ᶠ x in 𝓝 (p 1), 0 < -a * (H (K.curve x) - d)) ∧
    (∃ᶠ x in 𝓝 (p (slot j)), 0 < Model.orient j * (H (K.curve x) - d)) ∧
    (0 < a → ∀ m ∈ uIoo (p 0) (p 1), H (K.curve m) ≤ d) ∧
    (a < 0 → ∀ m ∈ uIoo (p 1) (p 2), d ≤ H (K.curve m)) := by
  have eq := force_zero ha ij na nw si sj no ord ap positive negative
  subst i
  simp only [if_true] at sj
  have q : ∃ᶠ x in 𝓝 (p 1), 0 < -a * (H (K.curve x) - d) := by
    simpa [slot,Model.orient] using si
  have partner := axis_partner (p := p) (H := H) (K := K) (d := d) ij sj
  refine ⟨rfl,q,sj,?_,?_⟩
  · intro pos m hm
    apply le_of_not_gt
    intro above
    refine no ((ap _ above.ne').test (b := true) (ord.before hm) above ?_)
    intro v vi vj
    refine Or.inl ⟨?_,partner v vj⟩
    rw [show v 1 = p 1 from vi]
    exact q.mono fun x hx => sub_neg.mp (neg_of_mul_pos_right hx (neg_nonpos.mpr pos.le))
  · intro neg m hm
    apply le_of_not_gt
    intro below
    have above : -d < (-H) (K.curve m) := neg_lt_neg below
    refine no ((reverse_approx ap _ above.ne').test (b := false) (ord.marked hm) above ?_)
    intro v vi vj
    refine Or.inl ⟨?_,?_⟩
    · rw [show v 1 = p 1 from vi]
      exact q.mono fun x hx => neg_lt_neg (sub_pos.mp
        (pos_of_mul_pos_right hx (neg_nonneg.mpr neg.le)))
    · simpa [Partner,neg_lt_neg_iff] using partner v vj

end Tame.Ray.Box
