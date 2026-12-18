module

public import CommonFarRear

@[expose] public section

/-! A version of fixed recovery that keeps both rear frame points
in their component. At rank two the actual projected times already
work, even if one of their limits is a section endpoint. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem late_fixed_rear (label : c.i = 4 ∨ c.j = 1) (ht : c.lateTrim) (o : c.ordered)
    (rev : Bool) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 (fiveTimes c.t rev)) :
    ∀ᶠ k in atTop, ∃ v ∈ U, c.Keeps rev v (c.actualFive rev k) ∧
      ScaleArray.Cluster.Rebuilt (K := K) E rev v ∧
      K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J := by
  let p := fiveTimes c.t rev
  by_cases exc : c.exception
  · obtain ⟨hw,hz⟩ := exceptional_rear c label exc
    have near : ∀ᶠ v in 𝓝 p, K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J := by
      have w : ∀ᶠ s in 𝓝 (p 2), K.curve s ∈ A.J := by
        cases rev
        · change ∀ᶠ s in 𝓝 (c.t 3 + 0), K.curve s ∈ A.J
          rwa [add_zero]
        change ∀ᶠ s in 𝓝 (c.t 4 + 0), K.curve s ∈ A.J
        rwa [add_zero]
      have z : ∀ᶠ s in 𝓝 (p 3), K.curve s ∈ A.J := by
        cases rev
        · change ∀ᶠ s in 𝓝 (c.t 4 + 0), K.curve s ∈ A.J
          rwa [add_zero]
        change ∀ᶠ s in 𝓝 (c.t 3 + 0), K.curve s ∈ A.J
        rwa [add_zero]
      exact (((continuous_apply 2).tendsto p).eventually w).and
        (((continuous_apply 3).tendsto p).eventually z)
    filter_upwards [c.late_fixed ht o rev pen _ (inter_mem hu near)] with k hk
    obtain ⟨v,⟨inU,inside⟩,keep,recov⟩ := hk
    exact ⟨v,inU,keep,recov,inside⟩
  let M := K.curve (c.t 0) + E.n
  have off : E.H M ≠ E.d := by
    have start : E.H (K.curve (c.t 0)) = E.d := by
      have h := c.on_plane 0
      rw [E.plane] at h
      exact h
    simp [M,start,E.normalized]
  have strict := c.rank_two E.plane off pen exc
  have cv : Tendsto (fun k => K.curve ∘ c.actualFive rev k) atTop (𝓝 (K.curve ∘ p)) :=
    tendsto_pi_nhds.mpr fun j =>
      (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp (c.actual_conv rev) j)
  filter_upwards [(c.actual_conv rev).eventually (eventually_mem_set.mpr hu),
    (c.actual_conv rev).eventually (c.in_order o rev),cv.eventually (strict.open_in_plane off)]
    with k hk ord good
  have pl := c.actual_plane rev k
  have st : StrictAt (K.curve ∘ c.actualFive rev k) M := good pl
  refine ⟨_,hk,⟨rfl,rfl⟩,⟨ord,pl,fun _ away => st.new_marker pl away⟩,?_⟩
  have w := (A.pin.ends _ _ (c.signed k).1).2.2
  simp only [ScaleArray.Cluster.actualFive,curve_fiveTimes]
  cases rev
  · exact w
  exact w.symm

end
end Tame.Ray.Box.Common
