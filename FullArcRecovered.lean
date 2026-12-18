module

public import FullArcLimit
public import ArcRelift
public import ArcSide

@[expose] public section

/-! Recover the three movable vertices in the same turn, with their
original limiting parameters. The recovered S lies off every axis
through U,V that is transverse in the given plane. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 4 → ℝ} {q : Fin 6 → ℝ} {y : Fin 4 → ℝ}

theorem Track.recovered (h : Track A E a b rev m k z x q y)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b) :
    let w := initialTime rev a b
    let u := finalTime rev a b
    ∃ r s t : ℕ → ℝ, Tendsto r atTop (𝓝 (y 0)) ∧ Tendsto s atTop (𝓝 (y 1)) ∧
      Tendsto t atTop (𝓝 (y 2)) ∧
      (∀ i, Arc.Across w (r i) (s i) (t i) u (x i 3)) ∧
      (∀ i, Triangle.Narrow (K.curve u) (K.curve (t i)) (K.curve (s i))
        (K.curve (r i)) (K.curve (x i 3)) (A.narrowBound (m i) 0)) ∧
      ∀ i (X : Space →ₗ[ℝ] ℝ) (Y : Space), E.H Y = 0 → X Y = 1 →
        X (K.curve (x i 3)-K.curve u) = 0 → X (K.curve (s i)-K.curve u) ≠ 0 := by
  intro w u
  choose v hv using h.fixed_arc same
  let p (i) := projected A rev (z i)
  let d (i) := u - v i 0
  let g (j : Fin 5) (i : ℕ) := v i j + d i
  have move (j : Fin 5) (l : Fin 4)
      (eq : ∀ i, p i j + (u - p i 0) = x i l) : Tendsto (g j) atTop (𝓝 (y l)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(A.p_zero.comp h.mono.tendsto_atTop).eventually_lt_const (half_pos he),
      Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp h.lifts l) _ (half_pos he)] with i hi hi'
    have near : dist (v i j) (p i j) < ε/2 :=
      (dist_le_pi_dist (v i) (p i) j).trans_lt ((hv i).1.trans hi)
    have same0 : v i 0 = p i 0 := (hv i).2.1
    have bound : dist (g j i) (x i l) < ε/2 := by
      unfold g d
      rw [← eq i,same0,dist_add_right]
      exact near
    exact (dist_triangle _ (x i l) _).trans_lt ((add_lt_add bound hi').trans_eq (add_halves ε))
  have eq (i) := (h.stage i).projected_lifts full.lt
  have link (i) := (h.stage i).relift full.lt (v i) (hv i).2.2.2.1.1
    (hv i).2.1 (hv i).2.2.1 (hv i).2.2.2.2.2.2.2 full (hv i).2.2.2.2.2.1
  refine ⟨g 3,g 2,g 1,move 3 0 (fun i => (eq i).1),move 2 1 (fun i => (eq i).2.1),
    move 1 2 (fun i => (eq i).2.2),fun i => (link i).2.2.2,?_,?_⟩
  · intro i
    obtain ⟨per,uu,vv,_⟩ := link i
    unfold g d u
    rw [per,per,per,uu,vv]
    exact (hv i).2.2.2.2.1
  intro i X Y hy xy xv
  obtain ⟨per,uu,vv,_⟩ := link i
  obtain ⟨_,_,_,⟨_,pl,st⟩,n,_⟩ := hv i
  let M := K.curve (v i 0) + E.n
  have off : E.H M ≠ E.d := by simp [M,pl,E.normalized]
  unfold g d u
  unfold u at xv
  rw [per,uu]
  rw [vv,uu] at xv
  exact n.off (st M off).2 off (pl 0) (pl 2) (pl 3) hy xy xv

end
end Tame.Ray.Box.Common
