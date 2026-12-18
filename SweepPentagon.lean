module

public import SweepBracket

@[expose] public section

/-!
# Resolving a pentagon obtained from an alternating bracket

Write the lifted pentagon in the order E,Q,F,G,P. The first mixed hit
P is positive. In the first case Q admits a negative sign, so Q is
outside J and there is a positive marker strictly between Q and F. In
the second case G admits a positive sign and it suffices for E or Q
to be outside J. Only the two active contacts must be retained under
approximation. The result also applies to an individual strict pentagon.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Topology Filter Triangle Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} (mix : MixedEnds A E rev)
    {p : Fin 5 → ℝ} {M : Space}
include mix

private theorem after_Q (ord : FiveOrder p) (q : K.curve (p 1) ∉ A.J)
    (f : K.curve (p 2) ∈ A.J) :
    ∃ u ∈ uIoo (p 1) (p 2), E.d < E.H (K.curve u) := by
  rcases ord with ⟨inc,span⟩|⟨dec,span⟩
  · have h := inc (show (1 : Fin 5) < 2 by decide)
    have i := inc (show (0 : Fin 5) < 1 by decide)
    have j := inc (show (2 : Fin 5) < 4 by decide)
    exact (mix.final false (p 1) ((p 1 + p 2)/2) (p 2)
      ⟨by linarith only [h],by linarith only [h],by linarith only [i,j,span]⟩ q f).1
  · have h := dec (show (1 : Fin 5) < 2 by decide)
    have i := dec (show (0 : Fin 5) < 1 by decide)
    have j := dec (show (2 : Fin 5) < 4 by decide)
    exact (mix.final true (p 1) ((p 1 + p 2)/2) (p 2)
      ⟨by linarith only [h],by linarith only [h],by linarith only [i,j,span]⟩ q f).1

private theorem between_EF (ord : FiveOrder p)
    (outside : K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J)
    (f : K.curve (p 2) ∈ A.J) :
    ∃ u ∈ uIoo (p 0) (p 2), E.d < E.H (K.curve u) := by
  rcases outside with e | q
  · rcases ord with ⟨inc,span⟩|⟨dec,span⟩
    · exact (mix.final false (p 0) (p 1) (p 2) ⟨inc (by decide),inc (by decide),
        (inc (show (2 : Fin 5) < 4 by decide)).trans span⟩ e f).1
    · exact (mix.final true (p 0) (p 1) (p 2) ⟨dec (by decide),dec (by decide),
        span.trans (by linarith only [dec (show (2 : Fin 5) < 4 by decide)])⟩ e f).1
  obtain ⟨u,hu,h⟩ := mix.after_Q ord q f
  refine ⟨u,?_,h⟩
  rcases ord with ⟨inc,_⟩|⟨dec,_⟩
  · rw [uIoo_of_lt (inc (by decide : (1 : Fin 5) < 2))] at hu
    rw [uIoo_of_lt (inc (by decide : (0 : Fin 5) < 2))]
    exact ⟨(inc (show (0 : Fin 5) < 1 by decide)).trans hu.1, hu.2⟩
  · rw [uIoo_of_gt (dec (by decide : (1 : Fin 5) < 2))] at hu
    rw [uIoo_of_gt (dec (by decide : (0 : Fin 5) < 2))]
    exact ⟨hu.1,hu.2.trans (dec (show (0 : Fin 5) < 1 by decide))⟩

theorem sweep_negative_Q (ord : FiveOrder p) (f : K.curve (p 2) ∈ A.J)
    (pos : Access K E 1 (K.curve (p 4))) (neg : Access K E (-1) (K.curve (p 1)))
    (ap : Approximable K E.H E.d M p 1 4) : HasTrefoilHexagon K := by
  have below : ∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d := by
    simpa [access_curve,neg_sub,sub_pos] using neg
  have above : ∃ᶠ x in 𝓝 (p 4), E.d < E.H (K.curve x) := by
    simpa [access_curve,sub_pos] using pos
  have out : K.curve (p 1) ∉ A.J := by
    intro q
    obtain ⟨_,lt,le⟩ := (below.and_eventually (mix.near_J _ q)).exists
    exact lt.not_ge le
  obtain ⟨u,hu,h⟩ := mix.after_Q ord out f
  refine (ap.change h.ne').test (b := false) (ord.marked hu) h ?_
  intro v vq vt
  refine Or.inl ⟨by rw [vq]; exact below, Or.inr (Or.inr (Or.inr ?_))⟩
  rw [vt]
  exact above

theorem sweep_positive_G (ord : FiveOrder p) (f : K.curve (p 2) ∈ A.J)
    (outside : K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J)
    (pos : Access K E 1 (K.curve (p 4))) (other : Access K E 1 (K.curve (p 3)))
    (ap : Approximable K E.H E.d M p 3 4) : HasTrefoilHexagon K := by
  have above : ∃ᶠ x in 𝓝 (p 4), E.d < E.H (K.curve x) := by
    simpa [access_curve,sub_pos] using pos
  have g : ∃ᶠ x in 𝓝 (p 3), E.d < E.H (K.curve x) := by
    simpa [access_curve,sub_pos] using other
  obtain ⟨u,hu,h⟩ := mix.between_EF ord outside f
  by_contra no
  refine exclude_paired no ord ap u hu h ?_
  intro v vg vt
  rw [vg,vt]
  exact Or.inl ⟨Or.inr g,Or.inr above⟩

theorem sweep_pentagon (ord : FiveOrder p) (f : K.curve (p 2) ∈ A.J)
    (pos : Access K E 1 (K.curve (p 4)))
    (signs : Access K E (-1) (K.curve (p 1)) ∨
      (Access K E 1 (K.curve (p 3)) ∧ (K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J)))
    (plane : ∀ i, E.H (K.curve (p i)) = E.d)
    (pen : StrictAt (K.curve ∘ p) M) : HasTrefoilHexagon K := by
  rcases signs with neg|⟨other,outside⟩
  · exact mix.sweep_negative_Q ord f pos neg (pen.approx plane)
  · exact mix.sweep_positive_G ord f outside pos other (pen.approx plane)

end
end Tame.Ray.Box.MixedEnds
