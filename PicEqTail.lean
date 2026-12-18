module

public import SubCluster

@[expose] public section

/-! A predicate checked along every convergent signed extraction
eventually holds for all records with these signs in the row. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem signed_tail (A : ScaleArray K L) (m n : ℕ) (E : PlaneEquation A.P)
    (i j : Fin 6) (a b : ℝ) (P : ∀ k, (A.test m n k).S → Prop)
    (pass : ∀ c : A.Cluster m n E a b, c.i = i → c.j = j →
      ∀ᶠ k in atTop, P (c.φ k) (c.z (c.φ k))) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S, A.Signed E a b i j z → P k z := by
  classical
  by_contra fail
  have many : ∃ᶠ k in atTop, ∃ z : (A.test m n k).S, A.Signed E a b i j z ∧ ¬ P k z := by
    apply (not_eventually.mp fail).mono
    intro k h
    push Not at h
    exact h
  have pick (k : ℕ) : ∃ z : (A.test m n k).S,
      (∃ w : (A.test m n k).S, A.Signed E a b i j w ∧ ¬ P k w) →
        A.Signed E a b i j z ∧ ¬ P k z := by
    by_cases h : ∃ w : (A.test m n k).S, A.Signed E a b i j w ∧ ¬ P k w
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,fun _ => hz⟩
    obtain ⟨z,_⟩ := A.both (cell m n k) E 1 one_ne_zero
    exact ⟨z,fun yes => (h yes).elim⟩
  choose z hz using pick
  obtain ⟨f,mono,bad⟩ := extraction_of_frequently_atTop many
  obtain ⟨c,ei,ej,ez,sub⟩ := A.subcluster m n E i j a b f mono z
    (fun k => (hz _ (bad k)).1)
  obtain ⟨k,hk⟩ := (pass c ei ej).exists
  obtain ⟨l,ef⟩ := sub k
  rw [ez,ef] at hk
  exact (hz _ (bad l)).2 hk

end
end Tame.Ray.Box.ScaleArray
