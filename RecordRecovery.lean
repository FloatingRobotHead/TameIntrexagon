module

public import LateArm
public import PicEqTail

@[expose] public section

/-! Quantitative recovery on the original curve. The threshold for the
inner index works simultaneously for all signed records and all off-plane
markers, including markers moving toward a selected time. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ}

def projectFive (A : ScaleArray K L) {m n k : ℕ} (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) := fiveTimes (A.clock6 z ∘ fiveProjection i j) rev

def Departures (K : Knot) {P : Set Space} (F : PlaneEquation P) (a b : ℝ)
    (rev : Bool) (i j : Fin 6) (q : Fin 5 → ℝ) : Prop :=
  (∃ᶠ x in 𝓝 (q (slot (readLabel rev i))), 0 < (a * Model.orient i) * (F.H (K.curve x) - F.d)) ∧
  (∃ᶠ x in 𝓝 (q (slot (readLabel rev j))), 0 < (b * Model.orient j) * (F.H (K.curve x) - F.d))

structure Resolved (A : ScaleArray K L) (E : PlaneEquation A.P) (a b ε : ℝ)
    (rev : Bool) (i j : Fin 6) (q : Fin 5 → ℝ) : Prop where
  order : Cluster.InOrder rev q
  plane : ∀ l, E.H (K.curve (q l)) = E.d
  side : Departures K E a b rev i j q
  inside : ∀ l, l ≠ slot (readLabel rev i) → l ≠ slot (readLabel rev j) →
    q l ∈ interior (K.curve ⁻¹' A.P)
  fixed : ∃ v, dist v q < ε ∧ v (slot (readLabel rev i)) = q (slot (readLabel rev i)) ∧
    v (slot (readLabel rev j)) = q (slot (readLabel rev j)) ∧
    Cluster.Rebuilt (K := K) E rev v
  moving : ∀ x, E.H (K.curve x) ≠ E.d → ∃ v, dist v q < ε ∧
    Departures K E a b rev i j v ∧
    (∀ l, v l < x ↔ q l < x) ∧ (∀ l, x < v l ↔ x < q l) ∧
    Cluster.Rebuilt (K := K) E rev v
  windows : ∀ F ∈ ({E,E.flip} : Set (PlaneEquation A.P)), ∀ w : Bool,
    TestSigns w (fun x => F.H (K.curve x)) F.d q →
    ∀ x ∈ Window w q, F.H (K.curve x) ≤ F.d

theorem Cluster.resolve (c : A.Cluster m n E a b)
    (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (no : ¬ HasTrefoilHexagon K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, A.Resolved E a b ε rev c.i c.j (c.actualFive rev k) := by
  let p := fiveTimes c.t rev
  let U := Metric.ball p (ε/2)
  have hu : U ∈ 𝓝 p := Metric.ball_mem_nhds _ (half_pos he)
  have close {v q : Fin 5 → ℝ} (hv : v ∈ U) (hq : q ∈ U) : dist v q < ε := by
    have half : dist v p + dist q p < ε/2 + ε/2 :=
      add_lt_add (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hq)
    rw [add_halves] at half
    exact (dist_triangle_right _ _ _).trans_lt half
  have R := c.recovered ht o rev pen
  have hi := read_side E c.collapse rev c.i c.limiting_signs.2.1
  have hj := read_side E c.collapse rev c.j c.limiting_signs.2.2
  filter_upwards [R.order,c.actual_interiors ht o rev,R.conv.eventually
    (eventually_mem_set.mpr hu),R.fixed U hu,R.marker U hu,
    c.late_arm ht o rev R no E,c.late_arm ht o rev R no E.flip]
    with k ord inside near fix mark up down
  obtain ⟨v,hv,save,strict⟩ := fix
  refine ⟨ord,R.plane k,R.signs k,inside,⟨v,close hv near,save.1,save.2,strict⟩,?_,?_⟩
  · intro x off
    obtain ⟨w,hw,keep,lt,gt,ok⟩ := mark x off
    refine ⟨w,close hw near,?_,lt,gt,ok⟩
    unfold Departures
    rcases keep with h | h
    · rw [h.1,h.2]
      exact R.signs k
    rw [h.1,h.2]
    exact ⟨hi,hj⟩
  intro F hF
  simp only [mem_insert_iff,mem_singleton_iff] at hF
  rcases hF with rfl|rfl
  · exact up
  exact down

def Recovery (A : ScaleArray K L) (m n : ℕ) : Prop :=
  ∀ (E : PlaneEquation A.P) (a b ε : ℝ), 0 < ε →
  ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S), A.Signed E a b i j z →
    ∃ rev, A.mark z rev < A.mark z (!rev) ∧
      A.Resolved E a b ε rev i j (A.projectFive z rev i j)

theorem Ready.recovery (ready : A.Ready m) (no : ¬ HasTrefoilHexagon K) (n : ℕ) :
    A.Recovery m n := by
  intro E a b ε he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j a b
  intro c ei ej
  subst i j
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨rev,station,pen⟩ := c.pentagon pic
  filter_upwards [c.resolve ht o rev pen no he,c.station_gap_late station] with k re gap
  exact ⟨rev,(lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap,re⟩

end
end Tame.Ray.Box.ScaleArray
