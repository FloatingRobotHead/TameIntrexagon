module

public import ClusterArms
public import ClusterFlatEnds
public import ClusterTable

@[expose] public section

/-!
# The order of the station factors fixes the height direction

A paired test cannot use a positive displacement at the inward front
endpoint or the first rear endpoint. At either endpoint, the interval
already in the plane extends the closed arm bound to a neighborhood.
The remaining signs give the same oriented bound from Q to F in all cases.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

def armHeight (x : ℝ) := c.orientation * E.H (K.curve x)
def armLevel := c.orientation * E.d

private theorem labels
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) :
    c.firstLabel < c.lastLabel ∧ ¬ (c.firstLabel = 1 ∧ c.lastLabel = 4) ∧
    ¬ (c.firstLabel = 2 ∧ c.lastLabel = 3) := by
  have ij := c.limiting_signs.1
  have hf := c.not_front_pair ht
  have hr := c.not_rear_pair_opposite ht
  unfold firstLabel lastLabel
  split
  · exact ⟨ij,hf,hr⟩
  exact (by decide : ∀ i j : Fin 6, i < j → ¬ (i = 1 ∧ j = 4) → ¬ (i = 2 ∧ j = 3) →
    j.rev < i.rev ∧ ¬ (j.rev = 1 ∧ i.rev = 4) ∧ ¬ (j.rev = 2 ∧ i.rev = 3)) _ _ ij hf hr

private theorem signs :
    (∃ᶠ x in 𝓝 (c.armTimes (posIndex c.firstLabel)),
      0 < Model.orient c.firstLabel * (c.armHeight x - c.armLevel)) ∧
    (∃ᶠ x in 𝓝 (c.armTimes (posIndex c.lastLabel)),
      0 < -Model.orient c.lastLabel * (c.armHeight x - c.armLevel)) := by
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have hi := c.armIndex_sign _ si
  have hj := c.armIndex_sign _ sj
  simp only [c.armIndex_rear] at hi hj
  by_cases dir : c.forward
  · have eq (i) : posIndex i = c.armIndex i := by
      rw [armIndex,if_pos dir]
      rfl
    simp only [firstLabel,lastLabel,orientation,armHeight,armLevel,if_pos dir,eq]
    constructor
    · exact hi.mono fun x h => by convert h using 1; unfold Model.orient; ring
    exact hj.mono fun x h => by convert h using 1; unfold Model.orient; ring
  have eq (i : Fin 6) : posIndex i.rev = c.armIndex i := by
    rw [armIndex,if_neg dir]
    fin_cases i <;> rfl
  have rev (i : Fin 6) : Model.orient i.rev = Model.orient i := by
    fin_cases i <;> rfl
  simp only [firstLabel,lastLabel,orientation,armHeight,armLevel,if_neg dir,eq,rev]
  constructor
  · exact hj.mono fun x h => by convert h using 1; unfold Model.orient; ring
  exact hi.mono fun x h => by convert h using 1; unfold Model.orient; ring

private theorem no_positive {x y z : ℝ} {r : ℝ} (inside : x ∈ uIoo y z)
    (flat : ∀ u ∈ uIcc y x, E.H (K.curve u) = E.d)
    (bound : ∀ u ∈ uIcc x z, r * c.armHeight u ≤ r * c.armLevel) :
    ¬ (∃ᶠ u in 𝓝 x, r * c.armLevel < r * c.armHeight u) := by
  intro pos
  obtain ⟨u,hu,loc⟩ := (pos.and_eventually (isOpen_Ioo.eventually_mem inside)).exists
  rcases uIcc_subset_uIcc_union_uIcc (b := x) (uIoo_subset_uIcc_self loc) with s|s
  · exact hu.ne (by rw [armHeight,armLevel,flat u s])
  exact hu.not_ge (bound u s)

private theorem block (no : ¬ HasTrefoilHexagon K)
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (ind : c.independent) (pic : c.picture)
    (r : ℝ) (pair : Paired (fun x => r * c.armHeight x) (r * c.armLevel)
      (c.armTimes 0) (c.armTimes 2) (c.armTimes 3) (c.armTimes 4))
    (k : Fin 6) (used : k = c.firstLabel ∨ k = c.lastLabel) (index : k = 1 ∨ k = 3) :
    ¬ (∃ᶠ x in 𝓝 (c.armTimes (posIndex k)), r * c.armLevel < r * c.armHeight x) := by
  let H := r • c.orientation • E.H
  have pl (i) : H (K.curve (c.armTimes i)) = r * c.armLevel := by
    change r * (c.orientation * E.H (K.curve (c.armTimes i))) = _
    rw [c.arm_plane]
    rfl
  have pent (M) (off : H M ≠ r * c.armLevel) : StrictAt (K.curve ∘ c.armTimes) M :=
    c.strict_at ind pic M (fun e => off (congrArg (fun x => r * (c.orientation * x)) e))
  have b := paired_arm_bound no (c.arm_order ind pic) pl pent pair
  rcases index with rfl|rfl
  · obtain ⟨y,inside,flat⟩ := c.front_extension ht used
    exact c.no_positive inside flat b
  obtain ⟨y,inside,flat⟩ := c.rear_extension ht used
  rw [uIcc_comm] at b
  exact c.no_positive inside flat b

/-- The labels in the chosen direction are Q, inward front, G, F,
outward front, T. Both front labels represent E in the limit. -/
def residual (i j : Fin 6) : Prop :=
  (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 4 ∧ j = 5)

private theorem residual_of_pair :
    ∀ i j : Fin 6, i < j → ¬ (i = 1 ∧ j = 4) → i ≠ 0 → i ≠ 3 → j ≠ 3 →
      ¬ (i = 1 ∧ j = 2) → residual i j := by
  unfold residual
  decide

structure CanonicalControl : Prop where
  direction : c.orientation ≠ 0
  labels : c.firstLabel < c.lastLabel
  first : ∃ᶠ x in 𝓝 (c.armTimes (posIndex c.firstLabel)),
    0 < Model.orient c.firstLabel * (c.armHeight x - c.armLevel)
  last : ∃ᶠ x in 𝓝 (c.armTimes (posIndex c.lastLabel)),
    0 < -Model.orient c.lastLabel * (c.armHeight x - c.armLevel)
  bound : ∀ x ∈ uIcc (c.armTimes 1) (c.armTimes 2), c.armHeight x ≤ c.armLevel
  cases :
    let p := c.armTimes
    let h := c.armHeight
    let d := c.armLevel
    (c.firstLabel = 0 ∧ (∃ᶠ x in 𝓝 (p 1), h x < d) ∧ Partner false h d (p 0) (p 2) (p 3) (p 4) ∧
      ((∀ᶠ x in 𝓝 (p 1), h x ≤ d) ∨
        ((∃ᶠ x in 𝓝 (p 1), d < h x) ∧ ∀ x ∈ uIcc (p 0) (p 1), d ≤ h x))) ∨
    (residual c.firstLabel c.lastLabel ∧ Paired h d (p 0) (p 2) (p 3) (p 4) ∧
      ∀ x ∈ uIcc (p 0) (p 2), h x ≤ d)

theorem canonical_control (no : ¬ HasTrefoilHexagon K) (ha : a ≠ 0)
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (ind : c.independent) (pic : c.picture) : c.CanonicalControl := by
  have dir : c.orientation ≠ 0 := by unfold orientation; split; exact ha; exact neg_ne_zero.mpr ha
  have ord := c.arm_order ind pic
  let H := c.orientation • E.H
  have pl (i) : H (K.curve (c.armTimes i)) = c.armLevel := by
    change c.orientation * E.H (K.curve (c.armTimes i)) = _
    rw [c.arm_plane]
    rfl
  have pent (M) (off : H M ≠ c.armLevel) : StrictAt (K.curve ∘ c.armTimes) M :=
    c.strict_at ind pic M (fun e => off (congrArg (c.orientation * ·) e))
  obtain ⟨lt,front,rear⟩ := c.labels ht
  obtain ⟨hi,hj⟩ := c.signs
  rcases canonical_pair (h := c.armHeight) (d := c.armLevel) (p := c.armTimes)
      lt front rear hi hj (c.block no ht ind pic) with ⟨q,neg,partner⟩|⟨i0,i3,j3,ip,pair⟩
  · obtain ⟨bound,h⟩ := split_arm_bound no ord pl pent neg partner
    exact ⟨dir,lt,hi,hj,bound,Or.inl ⟨q,neg,partner,h⟩⟩
  have sub : uIcc (c.armTimes 1) (c.armTimes 2) ⊆ uIcc (c.armTimes 0) (c.armTimes 2) :=
    uIcc_subset_uIcc (uIoo_subset_uIcc_self ord.gap) right_mem_uIcc
  have bound := paired_arm_bound no ord pl pent pair
  exact ⟨dir,lt,hi,hj,fun _ hx => bound _ (sub hx),
    Or.inr ⟨residual_of_pair _ _ lt front i0 i3 j3 ip,pair,bound⟩⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
