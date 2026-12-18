module

public import LateMarkerClock
public import MovingMarker

@[expose] public section

/-!
# Strict pentagons recovered from late records

Each recovered pentagon has the same traversal direction as its model.
Without a marker, it keeps the exact selected points in the original
record. With an arbitrary marker it keeps either these same points or
both limits, and preserves all comparisons of the marker with the five
projected times. All markers are handled under the same cutoff.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def Keeps (rev : Bool) (v q : Fin 5 → ℝ) : Prop :=
  v (slot (readLabel rev c.i)) = q (slot (readLabel rev c.i)) ∧
  v (slot (readLabel rev c.j)) = q (slot (readLabel rev c.j))

def InOrder (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  FiveOrder v ∧ (if rev then StrictAnti v else StrictMono v)

def Rebuilt {P : Set Space} (E : PlaneEquation P) (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  InOrder rev v ∧ (∀ b, E.H (K.curve (v b)) = E.d) ∧
    ∀ M, E.H M ≠ E.d → StrictAt (K.curve ∘ v) M

def FixedRecovery (rev : Bool) : Prop :=
  ∀ U ∈ 𝓝 (fiveTimes c.t rev), ∀ᶠ k in atTop, ∃ v ∈ U,
    c.Keeps rev v (c.actualFive rev k) ∧ Rebuilt (K := K) E rev v

def MarkerRecovery (rev : Bool) : Prop :=
  ∀ U ∈ 𝓝 (fiveTimes c.t rev), ∀ᶠ k in atTop, ∀ x : ℝ, E.H (K.curve x) ≠ E.d →
    ∃ v ∈ U,
      (c.Keeps rev v (c.actualFive rev k) ∨ c.Keeps rev v (fiveTimes c.t rev)) ∧
      (∀ b, v b < x ↔ c.actualFive rev k b < x) ∧
      (∀ b, x < v b ↔ x < c.actualFive rev k b) ∧ Rebuilt (K := K) E rev v

structure Recovered (rev : Bool) : Prop where
  conv : Tendsto (c.actualFive rev) atTop (𝓝 (fiveTimes c.t rev))
  order : ∀ᶠ k in atTop, InOrder rev (c.actualFive rev k)
  plane : ∀ k b, E.H (K.curve (c.actualFive rev k b)) = E.d
  selected : ∀ k, c.Selected rev k
  signs : ∀ k, c.ActualSigns rev k
  fixed : c.FixedRecovery rev
  marker : c.MarkerRecovery rev

theorem in_order (o : c.ordered) (rev : Bool) :
    ∀ᶠ v in 𝓝 (fiveTimes c.t rev), InOrder rev v := by
  let p := fiveTimes c.t rev
  have mono : ∀ᶠ v in 𝓝 p, ∀ i j, p i < p j → v i < v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : p i < p j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt h).mono fun _ hv _ => hv
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [(fiveOrder o rev).stable,mono] with v ord mv
  refine ⟨ord,?_⟩
  unfold p at mv
  cases rev
  · simp only [Bool.false_eq_true,if_false]
    have hp : StrictMono (fiveTimes c.t false) := by
      obtain ⟨h₀,h₂,h₃,h₄,_⟩ := o
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₀,h₂,h₃,h₄]
    exact fun _ _ h => mv _ _ (hp h)
  · simp only [if_true]
    have hp : StrictAnti (fiveTimes c.t true) := by
      obtain ⟨_,h₂,h₃,h₄,h₅⟩ := o
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i <;> simp [fiveTimes,fiveIdx,h₂,h₃,h₄,h₅]
    exact fun _ _ h => mv _ _ (hp h)

theorem selected_distinct (ht : c.lateTrim) (rev : Bool) :
    slot (readLabel rev c.i) ≠ slot (readLabel rev c.j) := by
  have h := slot_ne (c.labels ht rev).1 (c.labels ht rev).2.1
  cases rev
  · exact h
  · exact h.symm

theorem late_fixed (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) : c.FixedRecovery rev := by
  intro U hu
  let M := K.curve (c.t 0) + E.n
  have first : E.H (K.curve (c.t 0)) = E.d := by
    have h := c.on_plane 0
    rw [E.plane] at h
    exact h
  have off : E.H M ≠ E.d := by
    simp [M,first,E.normalized]
  have ap := c.approximable E.plane off pen (fiveOrder o rev)
    (c.selected_distinct ht rev) (read_curve K c.t c.collapse rev c.i)
      (read_curve K c.t c.collapse rev c.j)
  have nh := inter_mem hu (c.in_order o rev)
  filter_upwards [(c.actual_conv rev).eventually (ap.nearby off _ nh)] with k fit
  obtain ⟨v,⟨vu,ord⟩,vi,vj,pl,st⟩ := fit (c.actual_plane rev k)
  exact ⟨v,vu,⟨vi,vj⟩,ord,pl,fun _ outside => st.new_marker pl outside⟩

theorem late_marker (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) : c.MarkerRecovery rev := by
  intro U hu
  have nh := inter_mem hu (c.in_order o rev)
  have move := c.moving_marker E.plane pen (fiveOrder o rev) (c.selected_distinct ht rev)
    (read_curve K c.t c.collapse rev c.i) (read_curve K c.t c.collapse rev c.j) _ nh
  filter_upwards [(c.actual_conv rev).eventually move,c.actual_interiors ht o rev]
    with k fit inside x off
  obtain ⟨v,⟨vu,ord⟩,kept,cmp,pl,st⟩ := fit (c.actual_plane rev k)
    (fun b bi bj => subset_closure (inside b bi bj)) x off
  refine ⟨v,vu,kept,cmp,?_,ord,pl,fun _ outside => st.new_marker pl outside⟩
  intro b
  have ne₁ : v b ≠ x := fun h => off (h ▸ pl b)
  have ne₂ : c.actualFive rev k b ≠ x := fun h => off (h ▸ c.actual_plane rev k b)
  rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq, or_iff_left ne₁,
    or_iff_left ne₂,cmp]

theorem recovered (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) : c.Recovered rev :=
  ⟨c.actual_conv rev,(c.actual_conv rev).eventually (c.in_order o rev),c.actual_plane rev,
    c.selected ht rev,c.actual_signs ht rev,c.late_fixed ht o rev pen,c.late_marker ht o rev pen⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
