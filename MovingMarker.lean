module

public import MovingMarkerOrder
public import MovingMarkerPin

@[expose] public section

/-!
# Uniform recovery for a marker outside the plane

The marker may lie arbitrarily close to any of the five parameters.
If it lies near the one exceptional mobile position, choose the
replacement there on the required side of the marker and leave the
two selected limiting positions fixed. Otherwise retain the two
selected parameters of the nearby record. Both constructions keep
the marker in its original place relative to all five labels.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)
  {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {i j : Fin 5} {rev : Bool}

theorem moving_marker (eqn : A.P = {x | H x = d})
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (ord : FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    let p := fiveTimes c.t rev
    ∀ U ∈ 𝓝 p, ∀ᶠ q in 𝓝 p, (∀ b, H (K.curve (q b)) = d) →
      (∀ b, b ≠ i → b ≠ j → q b ∈ closure (interior (K.curve ⁻¹' A.P))) →
      ∀ x : ℝ, H (K.curve x) ≠ d →
        ∃ v ∈ U, ((v i = q i ∧ v j = q j) ∨ (v i = p i ∧ v j = p j)) ∧
          (∀ b, (v b < x ↔ q b < x)) ∧
          (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) (K.curve x) := by
  intro p U hu
  by_cases witness : ∃ M : Space, H M ≠ d
  case neg =>
    exact Eventually.of_forall fun _ _ _ x hx => (witness ⟨K.curve x,hx⟩).elim
  obtain ⟨M,off⟩ := witness
  by_cases exc : c.exception
  case neg =>
    have strict := c.rank_two eqn off pen exc
    have cv : Continuous (fun q : Fin 5 → ℝ => K.curve ∘ q) :=
      continuous_pi fun b => K.continuous.comp (continuous_apply b)
    filter_upwards [hu,(cv.tendsto p).eventually (strict.open_in_plane off)]
      with q qu good plane _ x hx
    exact ⟨q,qu,Or.inl ⟨rfl,rfl⟩,fun _ => Iff.rfl,plane,(good plane).new_marker plane hx⟩
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  obtain ⟨k,ki,kj,ac⟩ := two_across free (c.five_cover rev) ij hi hj
  have inter (b) (bk : b ≠ k) (bi : b ≠ i) (bj : b ≠ j) :
      ∀ᶠ t in 𝓝 (p b), H (K.curve t) = d := by
    have h := (B.cross_access (ac b bk bi bj)).1
    rw [eqn] at h
    exact h
  obtain ⟨r,hr,win⟩ := marker_windows ord inter
  let W := U ∩ Metric.ball p r
  have hw : W ∈ 𝓝 p := inter_mem hu (Metric.ball_mem_nhds p hr)
  have line (b) : B.F (K.curve (p b)) = B.d := by
    unfold p; rw [curve_fiveTimes]; exact B.vanishes _
  have pin := B.request free eqn off pen ord (c.five_on eqn rev) line ij ki kj ac W hw
  have ap := c.approximable eqn off pen ord ij hi hj
  filter_upwards [Metric.ball_mem_nhds p hr,ap.nearby off W hw,
    ((continuous_apply k).tendsto p).eventually pin] with q close nearby req plane touch x hx
  have qc := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp close)
  by_cases near : dist x (p k) < r
  · have ne : q k ≠ x := fun e => hx (e ▸ plane k)
    obtain ⟨v,⟨vu,vb⟩,vi,vj,vk,pv,strict⟩ := req (touch _ ki kj) _ (matching_side ne)
    refine ⟨v,vu,Or.inr ⟨vi,vj⟩,?_,pv,strict.new_marker pv hx⟩
    intro b
    by_cases bk : b = k
    · subst b; exact vk
    have far : ¬ dist x (p b) < r := by
      intro out
      have len := (win b bk).1
      have tri := dist_triangle (p b) x (p k)
      rw [dist_comm (p b) x] at tri
      linarith only [tri,len,near,out]
    exact side_when_far ((dist_pi_lt_iff hr).mp (Metric.mem_ball.mp vb) b) (qc b) far
  · obtain ⟨v,⟨vu,vb⟩,vi,vj,pv,strict⟩ := nearby plane
    refine ⟨v,vu,Or.inl ⟨vi,vj⟩,?_,pv,strict.new_marker pv hx⟩
    intro b
    by_cases bi : b = i
    · rw [bi,vi]
    by_cases bj : b = j
    · rw [bj,vj]
    apply side_when_far ((dist_pi_lt_iff hr).mp (Metric.mem_ball.mp vb) b) (qc b)
    by_cases bk : b = k
    · exact bk.symm ▸ near
    exact fun out => hx ((win b bk).2 bi bj _ out)

end
end Tame.Ray.Box.ScaleArray.Cluster
