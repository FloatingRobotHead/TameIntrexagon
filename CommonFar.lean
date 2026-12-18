module

public import CommonRecord
public import RecordRecovery

@[expose] public section

/-! In a common interval the positive marker lies in the forbidden
window whenever the negative hit is nearer. Keeping the recovered
record in the other direction also retains both prescribed times. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {ε : ℝ} {z : (A.test m n k).S}

theorem Marked.not_forward (h : Marked A E false z)
    (r : A.Resolved E 1 (-1) ε false 0 1 (A.projectFive z false 0 1)) : False := by
  let q := A.projectFive z false 0 1
  obtain ⟨neg,pos⟩ := r.side
  have signs : TestSigns false (fun t => E.H (K.curve t)) E.d q := by
    refine Or.inl ⟨?_,Or.inl ?_⟩
    · change ∃ᶠ x in 𝓝 (q 1), 0 < (1 * (-1)) * (E.H (K.curve x) - E.d) at neg
      simpa using neg
    change ∃ᶠ x in 𝓝 (q 0), 0 < (-1 * (-1)) * (E.H (K.curve x) - E.d) at pos
    simpa using pos
  obtain ⟨s,hs,up⟩ := h.2.2.2
  apply up.not_ge
  apply r.windows E (by simp) false signs
  change s ∈ uIoo (A.clock6 z 2 + 0) (A.clock6 z 3 + 0)
  rw [add_zero,add_zero,uIoo_of_lt (hs.1.trans hs.2)]
  exact hs

theorem Marked.not_backward (h : Marked A E true z)
    (r : A.Resolved E (-1) 1 ε true 4 5 (A.projectFive z true 4 5)) : False := by
  let q := A.projectFive z true 4 5
  obtain ⟨pos,neg⟩ := r.side
  have signs : TestSigns false (fun t => E.H (K.curve t)) E.d q := by
    refine Or.inl ⟨?_,Or.inl ?_⟩
    · change ∃ᶠ x in 𝓝 (q 1), 0 < (1 * (-1)) * (E.H (K.curve x) - E.d) at neg
      simpa using neg
    change ∃ᶠ x in 𝓝 (q 0), 0 < (-1 * (-1)) * (E.H (K.curve x) - E.d) at pos
    simpa using pos
  obtain ⟨s,hs,up⟩ := h.2.2.2
  apply up.not_ge
  apply r.windows E (by simp) false signs
  change s ∈ uIoo (A.clock6 z 5 + 0) (A.clock6 z 4 + 0)
  rw [add_zero,add_zero,uIoo_of_gt (hs.1.trans hs.2)]
  exact hs

theorem far_recovery (R : A.Recovery m n) (E : PlaneEquation A.P) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev ∧
      (if rev then A.Resolved E (-1) 1 ε false 4 5 (A.projectFive z false 4 5)
       else A.Resolved E 1 (-1) ε true 0 1 (A.projectFive z true 0 1)) := by
  filter_upwards [R E 1 (-1) ε he,R E (-1) 1 ε he] with k f b rev z h
  cases rev
  · obtain ⟨r,lt,re⟩ := f 0 1 z h.1
    cases r
    · exact (h.not_forward re).elim
    exact ⟨lt,re⟩
  obtain ⟨r,lt,re⟩ := b 4 5 z h.1
  cases r
  · exact ⟨lt,re⟩
  exact (h.not_backward re).elim

theorem far (R : A.Recovery m n) (E : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev := by
  filter_upwards [far_recovery R E zero_lt_one] with k ok rev z h
  exact (ok rev z h).1

theorem marked_far (A : ScaleArray K L) (E : PlaneEquation A.P) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev := by
  filter_upwards [A.ready] with m ready n
  exact far (ready.recovery no n) E

end
end Tame.Ray.Box.Common
