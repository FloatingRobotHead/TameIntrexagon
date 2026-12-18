module

public import CommonNarrowRear
public import CommonFarReady

@[expose] public section

/-! Recover the actual marked records, retaining U and V exactly,
with both rear times in the original section. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b ε : ℝ}

private theorem recover_narrow (ready : A.Ready m) (n : ℕ) (E : PlaneEquation A.P)
    (a b : ℝ) (i j : Fin 6) (label : i = 4 ∨ j = 1) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S, A.Signed E a b i j z →
      ∃ r, A.mark z r < A.mark z (!r) ∧
        let q := A.projectFive z r i j
        ∃ v, dist v q < ε ∧
          v (slot (readLabel r i)) = q (slot (readLabel r i)) ∧
          v (slot (readLabel r j)) = q (slot (readLabel r j)) ∧
          Cluster.Rebuilt (K := K) E r v ∧ K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
          (K.curve (q 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
          Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m n) := by
  apply A.signed_tail m n E i j a b
  intro c ei ej
  subst i j
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨r,station,pen⟩ := c.narrow_pentagon pic
  let p := fiveTimes c.t r
  let U := Metric.ball p (ε/2)
  have hu : U ∈ 𝓝 p := Metric.ball_mem_nhds _ (half_pos he)
  filter_upwards [narrow_rear c label ht o r pen U hu,
    (c.actual_conv r).eventually (eventually_mem_set.mpr hu),c.station_gap_late station]
    with k recov near gap
  obtain ⟨v,vin,⟨vi,vj⟩,reb,w,z⟩ := recov
  have half : dist v p + dist (c.actualFive r k) p < ε/2 + ε/2 :=
    add_lt_add (Metric.mem_ball.mp vin) (Metric.mem_ball.mp near)
  rw [add_halves] at half
  exact ⟨r,(lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap,v,
    (dist_triangle_right _ _ _).trans_lt half,vi,vj,reb,w,z⟩

theorem far_narrow (ready : A.Ready m) (no : ¬ HasTrefoilHexagon K) (n : ℕ)
    (E : PlaneEquation A.P) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev ∧
      let q := if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1
      ∃ v, dist v q < ε ∧ v 0 = q 0 ∧ v 4 = q 4 ∧
        Cluster.Rebuilt (K := K) E (!rev) v ∧ K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
          (K.curve (q 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
          Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m n) := by
  filter_upwards [far (ready.recovery no n) E,
    recover_narrow ready n E 1 (-1) 0 1 (by decide) he,
    recover_narrow ready n E (-1) 1 4 5 (by decide) he] with k ord f b rev z h
  have lt := ord rev z h
  refine ⟨lt,?_⟩
  cases rev
  · obtain ⟨r,hr,v,d,vi,vj,ok⟩ := f z h.1
    cases r
    · exact (lt_asymm lt hr).elim
    exact ⟨v,d,vj,vi,ok⟩
  obtain ⟨r,hr,v,d,vi,vj,ok⟩ := b z h.1
  cases r
  · exact ⟨v,d,vi,vj,ok⟩
  exact (lt_asymm lt hr).elim

end
end Tame.Ray.Box.Common
