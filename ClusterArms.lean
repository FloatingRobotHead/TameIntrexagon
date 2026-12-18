module

public import ClusterStrict
public import ClusterIndices
public import ClusterSigns
public import ClusterBounds

@[expose] public section

/-!
# The two alternatives for the active pair on a strict pentagon

Both scale orders are included. When the pair misses Q, one closed
half-space contains the whole arm E–F. When it includes Q, the bound
holds from Q to F. If Q is approached from both sides of the plane,
the opposite bound holds from E to Q.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

structure ArmControl : Prop where
  order : FiveOrder c.armTimes
  plane : ∀ i, E.H (K.curve (c.armTimes i)) = E.d
  strict : ∀ M, E.H M ≠ E.d → StrictAt (K.curve ∘ c.armTimes) M
  different : c.armIndex c.i ≠ c.armIndex c.j
  rear : ¬ ((c.armIndex c.i = 2 ∨ c.armIndex c.i = 3) ∧
    (c.armIndex c.j = 2 ∨ c.armIndex c.j = 3))
  bound : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
    let p := c.armTimes
    let h := fun x => r * E.H (K.curve x)
    let d := r * E.d
    (c.armIndex c.i ≠ 1 ∧ c.armIndex c.j ≠ 1 ∧
      Paired h d (p 0) (p 2) (p 3) (p 4) ∧ ∀ x ∈ uIcc (p 0) (p 2), h x ≤ d) ∨
    ((c.armIndex c.i = 1 ∨ c.armIndex c.j = 1) ∧ (∃ᶠ x in 𝓝 (p 1), h x < d) ∧
      Partner false h d (p 0) (p 2) (p 3) (p 4) ∧
      (∀ x ∈ uIcc (p 1) (p 2), h x ≤ d) ∧
      ((∀ᶠ x in 𝓝 (p 1), h x ≤ d) ∨
        ((∃ᶠ x in 𝓝 (p 1), d < h x) ∧ ∀ x ∈ uIcc (p 0) (p 1), d ≤ h x)))

theorem arm_control (no : ¬ HasTrefoilHexagon K) (ha : a ≠ 0)
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (ind : c.independent) (pic : c.picture) : c.ArmControl := by
  obtain ⟨ij,si,sj⟩ := c.limiting_signs
  have ord := c.arm_order ind pic
  have ne := c.armIndex_ne ij (c.not_front_pair ht)
  have rear : ¬ ((c.armIndex c.i = 2 ∨ c.armIndex c.i = 3) ∧
      (c.armIndex c.j = 2 ∨ c.armIndex c.j = 3)) := by
    rw [c.armIndex_rear,c.armIndex_rear]
    have bad := c.not_rear_pair_opposite ht
    omega
  refine ⟨ord,c.arm_plane,c.strict_at ind pic,ne,rear,?_⟩
  obtain ⟨r,sg,h⟩ := pair_classify (h := fun x => E.H (K.curve x)) (d := E.d)
    (p := c.armTimes) ha ne rear (c.armIndex_sign _ si) (c.armIndex_sign _ sj)
  have pl (i) : (r • E.H) (K.curve (c.armTimes i)) = r * E.d := by
    change r * E.H (K.curve (c.armTimes i)) = _
    rw [c.arm_plane]
  have pent (M) (off : (r • E.H) M ≠ r * E.d) : StrictAt (K.curve ∘ c.armTimes) M :=
    c.strict_at ind pic M (fun eq => off (congrArg (r * ·) eq))
  refine ⟨r,sg,?_⟩
  rcases h with ⟨i,j,pair⟩ | ⟨q,neg,partner⟩
  · exact Or.inl ⟨i,j,pair,paired_arm_bound no ord pl pent pair⟩
  exact Or.inr ⟨q,neg,partner,split_arm_bound no ord pl pent neg partner⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
