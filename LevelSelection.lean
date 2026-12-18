module

public import MissActive
public import SparsePlane

@[expose] public section

/-! Both path changes are made on the same box, after selecting
the two weights. The countably many equations are unchanged. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable (K : Knot) {τ w ν σ c : ℝ}

theorem level_selection (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hν : 0 < ν) (hc : 0 < c) (p μ : ℝ) (κ : Time)
    (no : ¬ HasTrefoilHexagon K)
    {L : ℕ → Bool → ℝ} {C : Bool → FrameBase τ → ℝ}
    (cc : ∀ i, Continuous (C i))
    (sel : ∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) → Selected K hw hs x) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ n x, (∀ i, growth K hw hs x i * C i x = L n i) →
        ∀ a b r s, Realized K hw hs σ c p μ κ E x a b r s → AheadHits K x a b →
          SparsePlane K (orderedTimes hw hs x a b) := by
  obtain ⟨E,ce,se,be,avoid⟩ := choose_hits_levels K hw hs (pathHit K w c p μ κ)
    (pathHit_possible K ht hw hs hν hc p μ κ) cc sel
  refine ⟨E,ce,se,be,?_⟩
  intro n x eq a b r s R ahead
  apply (sel n x eq).sparsePlane R.fit ahead no
  intro off P hp
  apply (avoid n x eq off P hp).on_six hw hs a b
  · intro mem
    refine ⟨r,R.redRange,?_⟩
    rw [nominal_red R]
    exact mem
  intro mem
  refine ⟨s,R.blueRange,?_⟩
  rw [nominal_blue R]
  exact mem

end
end Tame.Ray.Box
