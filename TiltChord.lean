module

public import WedgeChord
public import SecureBracket

@[expose] public section

/-!
# A chord and two contacts in a common tilted direction

The positive bracket supplies a uniform lower bound on the distance to
the origin. Choose the chord at a smaller radius, then read both brackets
at its slope. The first chord endpoint in traversal order selects which
side of the negative bracket must approach the contact.
-/
namespace Tame.Directions
open Set

theorem tilt_chord {b₁ b₂ w₁ w₂ z₁ z₂ : ℝ} {g h : ℝ → ℝ}
    (cg : Continuous g) (ch : Continuous h)
    (bw : Bracket (Icc w₁ w₂) (fun s => -g s) h)
    (bz : Bracket (Icc z₁ z₂) g h)
    (sur : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → ∃ s ∈ Icc b₁ b₂, i*g s + j*h s < 0)
    (asc : Bool) {d n : ℝ} (hd : 0 < d) (nd : n < d) :
    ∃ k r : ℝ, ∃ u ∈ Icc b₁ b₂, ∃ v ∈ Icc b₁ b₂,
      ∃ w ∈ Icc w₁ w₂, ∃ z ∈ Icc z₁ z₂,
      let f := fun s => h s - k*g s
      (if asc then u < v else v < u) ∧ f w = 0 ∧ f z = 0 ∧ g w < 0 ∧ 0 < g z ∧
        f u*f v < 0 ∧ (g u-r)*f v = (g v-r)*f u ∧ 0 < r ∧ r*d < g z*(d-n) ∧
        w ∈ closure {s | s ∈ Icc w₁ w₂ ∧ 0 < f u*f s} := by
  obtain ⟨δw, dw, εw, ew, W⟩ := bw.secure_neg cg.continuousOn ch.continuousOn
  obtain ⟨δ, dz, εz, ez, Z⟩ := bz.secure cg.continuousOn ch.continuousOn
  obtain ⟨_, ht, _⟩ := sur 1 0 (Or.inl one_ne_zero)
  letI : ConnectedSpace (Icc b₁ b₂) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (ht.1.trans ht.2))
  have surround (i j : ℝ) (hij : i ≠ 0 ∨ j ≠ 0) :
      ∃ s : Icc b₁ b₂, i*g s.val + j*h s.val < 0 := by
    obtain ⟨s, hs, lt⟩ := sur i j hij
    exact ⟨⟨s, hs⟩, lt⟩
  have rad : 0 < δ*(d-n)/d := div_pos (mul_pos dz (sub_pos.mpr nd)) hd
  obtain ⟨r, k, hr, small, tol, p, q, hp, hq, eq⟩ :=
    wedge_chord (fun s : Icc b₁ b₂ => g s.val) (fun s => h s.val)
      (cg.comp continuous_subtype_val) (ch.comp continuous_subtype_val)
      surround rad (lt_min ew ez)
  let f := fun s => h s - k*g s
  have cf : Continuous f := ch.sub (continuous_const.mul cg)
  have ne : p.val ≠ q.val := fun e => (show f p.val < f q.val from hp.trans hq).ne (congrArg f e)
  have ordered : ∃ u ∈ Icc b₁ b₂, ∃ v ∈ Icc b₁ b₂,
      (if asc then u < v else v < u) ∧ f u * f v < 0 ∧
      (g u-r)*f v = (g v-r)*f u := by
    by_cases ord : if asc then p.val < q.val else q.val < p.val
    · exact ⟨_, p.property, _, q.property, ord, mul_neg_of_neg_of_pos hp hq, eq⟩
    refine ⟨_, q.property, _, p.property, ?_, mul_neg_of_pos_of_neg hq hp, eq.symm⟩
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at ord ⊢
    · exact ord.lt_of_ne ne
    · exact ord.lt_of_ne ne.symm
  obtain ⟨u, hu, v, hv, ord, uv, line⟩ := ordered
  obtain ⟨z, hz, gz, fz, _⟩ := (Z k (lt_min_iff.mp tol).2).zero_neg cf.continuousOn
  have bound := (lt_div_iff₀ hd).mp small |>.trans
    (mul_lt_mul_of_pos_right (sub_pos.mp gz) (sub_pos.mpr nd))
  have chooseW : ∃ w ∈ Icc w₁ w₂, g w < 0 ∧ f w = 0 ∧
      w ∈ closure {s | s ∈ Icc w₁ w₂ ∧ 0 < f u*f s} := by
    have br := W k (lt_min_iff.mp tol).1
    have nu : f u ≠ 0 := (mul_ne_zero_iff.mp uv.ne).1
    rcases lt_or_gt_of_ne nu with neg | pos
    · obtain ⟨w, hw, gw, fw, cl⟩ := br.zero_neg cf.continuousOn
      refine ⟨w, hw, neg_pos.mp (dw.trans (sub_pos.mp gw)), fw, closure_mono ?_ cl⟩
      exact fun s hs => ⟨hs.1, mul_pos_of_neg_of_neg neg hs.2.2⟩
    · obtain ⟨w, hw, gw, fw, cl⟩ := br.zero_pos cf.continuousOn
      refine ⟨w, hw, neg_pos.mp (dw.trans (sub_pos.mp gw)), fw, closure_mono ?_ cl⟩
      exact fun s hs => ⟨hs.1, mul_pos pos hs.2.2⟩
  obtain ⟨w, hw, gw, fw, cl⟩ := chooseW
  exact ⟨k, r, u, hu, v, hv, w, hw, z, hz, ord, fw, fz, gw, dz.trans (sub_pos.mp gz),
    uv, line, hr, bound, cl⟩

end Tame.Directions
