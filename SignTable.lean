module

public import SignSlot
public import MarkerBalance
public import MarkerSigns

@[expose] public section

/-!
# Opposite requests with the nearer station first

The first column has positive sign in angular coordinates and the
second has negative sign. The two indicated times are the only ones
used by the tests. Thus a strict pentagon replacement may move all
three other times.
-/
namespace Tame.Ray.Box
open Filter Topology

set_option maxHeartbeats 850000 in
theorem sign_table {p : Fin 5 → ℝ} {h : ℝ → ℝ} {d : ℝ} {i j : Fin 6}
    (ij : i < j) (na : ¬ (i = 1 ∧ j = 4)) (nw : ¬ (i = 2 ∧ j = 3))
    (si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < Model.orient i * (h x - d))
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < -Model.orient j * (h x - d)) :
    (i = 0 ∧ (∃ᶠ x in 𝓝 (p 1), h x < d) ∧ ∀ v : Fin 5 → ℝ, v (slot j) = p (slot j) →
      Triangle.Partner false h d (v 0) (v 2) (v 3) (v 4)) ∨
    (∀ v : Fin 5 → ℝ, v (slot i) = p (slot i) → v (slot j) = p (slot j) →
      Triangle.Paired h d (v 0) (v 2) (v 3) (v 4)) ∨
    (i = 1 ∧ ∀ v : Fin 5 → ℝ, v (slot i) = p (slot i) → v (slot j) = p (slot j) →
      Triangle.Paired (-h) (-d) (v 0) (v 2) (v 3) (v 4)) := by
  fin_cases i <;> fin_cases j <;> simp at ij na nw
  all_goals simp [slot, Model.orient, neg_sub, sub_pos] at si sj ⊢
  · refine Or.inl ⟨si,fun v hv => ?_⟩
    rw [hv]; exact Or.inl sj
  · refine Or.inl ⟨si,fun v hv => ?_⟩
    rw [hv]; exact Or.inr (Or.inr (Or.inl sj))
  · refine Or.inl ⟨si,fun v hv => ?_⟩
    rw [hv]; exact Or.inr (Or.inl sj)
  · refine Or.inl ⟨si,fun v hv => ?_⟩
    rw [hv]; exact Or.inl sj
  · refine Or.inl ⟨si,fun v hv => ?_⟩
    rw [hv]; exact Or.inr (Or.inr (Or.inr sj))
  · refine Or.inr (fun v vi vj => ?_)
    rw [vi,vj]
    refine Or.inl ⟨Or.inr ?_, Or.inl ?_⟩
    · exact sj.mono fun _ hz => neg_lt_neg hz
    · exact si.mono fun _ hz => neg_lt_neg hz
  · refine Or.inr (fun v vi vj => ?_)
    rw [vi,vj]
    refine Or.inl ⟨Or.inl ?_, Or.inl ?_⟩
    · exact sj.mono fun _ hz => neg_lt_neg hz
    · exact si.mono fun _ hz => neg_lt_neg hz
  · refine Or.inl (fun v vi vj => ?_)
    rw [vi,vj]; exact Or.inr ⟨si,sj⟩
  · intro v vi vj
    rw [vi,vj]; exact Or.inl ⟨Or.inr si,Or.inl sj⟩
  · intro v vi vj
    rw [vi,vj]; exact Or.inl ⟨Or.inr si,Or.inr sj⟩
  · intro v vi vj
    rw [vi,vj]; exact Or.inl ⟨Or.inl si,Or.inl sj⟩
  · intro v vi vj
    rw [vi,vj]; exact Or.inl ⟨Or.inl si,Or.inr sj⟩
  · intro v vi vj
    rw [vi,vj]; exact Or.inr ⟨si,sj⟩

end Tame.Ray.Box
