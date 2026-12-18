module

public import PairedBrackets

@[expose] public section

namespace Tame.Directions
open Set

/-- A connected set strictly surrounding a missing point contains a chord
through it transverse to the prescribed horizontal line. -/
theorem transverse_chord {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (nz : ∀ z, y z = 0 → x z ≠ 0)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*x z + b*y z < 0) :
    ∃ p q, y p < 0 ∧ 0 < y q ∧ x p * y q = x q * y p := by
  have few (e p q : X) : connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q :=
    Or.inl (by simp only [PreconnectedSpace.connectedComponent_eq_univ])
  have varies (t : X) (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
      ∃ z ∈ connectedComponent t, a*x z + b*y z ≠ 0 := by
    obtain ⟨z,hz⟩ := sur a b h
    exact ⟨z,by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,hz.ne⟩
  rcases opposite_good x y cx cy nz few varies sur
      (countable_empty (α := ℝ)) (D := fun _ => {0}) (fun _ => countable_singleton _) with
    ⟨m,_,p,q,hp,hq,ep,eq⟩ | ⟨m,n,hn,p,q,hp,hq,ep,eq⟩
  · exact ⟨q,p,hq,hp,by rw [ep,eq]; ring⟩
  change n ≠ 0 at hn
  change y p = n * (x p - m * y p) at ep
  change y q = n * (x q - m * y q) at eq
  have det : x p * y q = x q * y p := by
    apply mul_left_cancel₀ hn
    linear_combination y p * eq - y q * ep
  rcases hn.lt_or_gt with h|h
  · exact ⟨p,q,ep.trans_lt (mul_neg_of_neg_of_pos h hp),
      eq.symm ▸ mul_pos_of_neg_of_neg h hq,det⟩
  exact ⟨q,p,eq.trans_lt (mul_neg_of_pos_of_neg h hq),
      ep.symm ▸ mul_pos h hp,det.symm⟩

end Tame.Directions
