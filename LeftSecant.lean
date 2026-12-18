module

public import PinnedSecant

@[expose] public section

/-!
# A quadrisecant through the left contact

On every sufficiently late row the two signs are both positive. On the
discarded initial rows any opposite-sign cluster fills out the sequence.
The sign of the second label may therefore vary with the outer index.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    (E : PlaneEquation A.P) (rev : Bool) (Y : Space)

theorem left_clusters
    (pin : ∀ᶠ m in atTop, ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev 1 i j z) :
    ∃ (b : ℕ → ℝ) (c : ∀ m, A.Cluster m 0 E 1 (b m)),
      ∀ᶠ m in atTop, K.curve ((c m).t (if rev then 5 else 2)) = Y ∧ (c m).StationOrder rev := by
  let row (m : ℕ) := ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev 1 i j z
  have pick (m : ℕ) : ∃ (b : ℝ) (c : A.Cluster m 0 E 1 b),
      row m → K.curve (c.t (if rev then 5 else 2)) = Y ∧ c.StationOrder rev := by
    by_cases h : row m
    · have p := A.contact_cluster E rev Y m 0 1 h
      rw [ite_self] at p
      obtain ⟨c,hc⟩ := p
      exact ⟨1,c,fun _ => hc⟩
    obtain ⟨c⟩ := A.cluster m 0 E 1 one_ne_zero
    exact ⟨-1,c,fun hm => (h hm).elim⟩
  choose b c hc using pick
  exact ⟨b,c,pin.mono fun m h => hc m h⟩

theorem left_quadrisecant
    (pin : ∀ᶠ m in atTop, ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev 1 i j z) :
    PinnedQuadrisecant K A.P A.I A.J rev Y := by
  obtain ⟨b,c,hc⟩ := A.left_clusters E rev Y pin
  exact A.quadrisecant_of_clusters E rev Y c hc

end
end Tame.Ray.Box.ScaleArray
