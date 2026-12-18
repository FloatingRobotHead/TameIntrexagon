module

public import CommonFarReady

@[expose] public section

/-! The negative hit is outside the common component. Cutting there
puts the recovered rear endpoint and the fixed front endpoint in the
same turn. Their entire intervening arc belongs to the component. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool} {ε : ℝ} {z : (A.test m n k).S}

theorem Marked.recovered_arc (h : Marked A E rev z) (same : A.I = A.J)
    {v : Fin 5 → ℝ} (ord : FiveOrder v)
    (a : v 0 = (if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1) 0)
    (b : v 4 = (if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1) 4)
    (w : K.curve (v 3) ∈ A.J) :
    K.curve (v 4) ∉ A.I ∧ ∀ u ∈ uIcc (v 0) (v 3), K.curve u ∈ A.I := by
  have ends : K.curve (v 0) ∈ A.I ∧ K.curve (v 4) ∉ A.I := by
    rw [a,b]
    cases rev
    · change K.curve (A.clock6 z 1 + 1) ∈ A.I ∧ K.curve (A.clock6 z 2 + 0) ∉ A.I
      rw [K.periodic,add_zero]
      exact ⟨(A.pin.ends _ _ h.1.1).2.1,h.2.2.1⟩
    change K.curve (A.clock6 z 0 + 0) ∈ A.I ∧ K.curve (A.clock6 z 5 + 0) ∉ A.I
    rw [add_zero,add_zero]
    exact ⟨(A.pin.ends _ _ h.1.1).1,h.2.2.1⟩
  rw [← same] at w
  refine ⟨ends.2,?_⟩
  rcases ord with ⟨mono,span⟩ | ⟨anti,span⟩
  · have off : K.curve (v 4 - 1) ∉ A.I := by
      rw [← K.periodic (v 4 - 1),sub_add_cancel]
      exact ends.2
    have l := mono (show (0:Fin 5) < 3 by decide)
    have r := mono (show (3:Fin 5) < 4 by decide)
    exact A.pin.left.in_turn (listed_closed A.pin.listed) off ends.1 w
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have l := anti (show (0:Fin 5) < 3 by decide)
  have r := anti (show (3:Fin 5) < 4 by decide)
  exact A.pin.left.in_turn (listed_closed A.pin.listed) ends.2 ends.1 w
    ⟨r.trans l,span⟩ ⟨r,l.trans span⟩

theorem far_arc (same : A.I = A.J) (ready : A.Ready m) (no : ¬ HasTrefoilHexagon K)
    (n : ℕ) (E : PlaneEquation A.P) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev ∧
      let q := if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1
      ∃ v, dist v q < ε ∧ v 0 = q 0 ∧ v 4 = q 4 ∧
        Cluster.Rebuilt (K := K) E (!rev) v ∧ K.curve (v 4) ∉ A.I ∧
        ∀ u ∈ uIcc (v 0) (v 3), K.curve u ∈ A.I := by
  filter_upwards [far_fixed ready no n E he] with k recov rev z h
  obtain ⟨lt,v,d,a,b,reb,_,w⟩ := recov rev z h
  exact ⟨lt,v,d,a,b,reb,h.recovered_arc same reb.1.1 a b w⟩

end
end Tame.Ray.Box.Common
