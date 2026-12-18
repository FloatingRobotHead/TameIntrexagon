module

public import ClusterCanonical
public import ConeReduction

@[expose] public section

/-!
# Arm bounds at every surviving nondegenerate cluster

Use the same subsequence for the planar picture, the two active
positions and the bounds along the arms. Only the branch with
independent planar coordinates needs an arm bound.
-/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def Controlled : Prop :=
  ∀ᶠ m in atTop, ∀ n, ∀ E : PlaneEquation A.P, ∀ a : ℝ, a ≠ 0 →
    ∃ c : A.Cluster m n E a (-a),
      (∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) ∧
      c.i < c.j ∧
      Displacement.upAt (fun t => (a * Model.orient c.i) * (E.H (K.curve t) - E.d))
        (c.t (modelToCyclic c.i)) ∧
      Displacement.upAt (fun t => (-a * Model.orient c.j) * (E.H (K.curve t) - E.d))
        (c.t (modelToCyclic c.j)) ∧
      K.curve (c.t (modelToCyclic c.i)) ∈ K.activeImage A.P ∧
      K.curve (c.t (modelToCyclic c.j)) ∈ K.activeImage A.P ∧
      c.t 1 = c.t 0 ∧ (∀ j, K.curve (c.t j) ∈ A.P) ∧ c.picture ∧
      (c.t (modelToCyclic c.i) ≠ c.t (modelToCyclic c.j) ∧
          c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧
          c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1 ∧ (c.independent ∨ c.LineMoves)) ∧
      (c.independent → c.ArmControl ∧ c.CanonicalControl)

theorem controlled (no : ¬ HasTrefoilHexagon K) : A.Controlled := by
  filter_upwards [A.pictures] with m rows
  intro n E a ha
  obtain ⟨c,ht,ij,si,sj,ai,aj,collapse,plane,pic,alt⟩ := rows n E a ha
  exact ⟨c,ht,ij,si,sj,ai,aj,collapse,plane,pic,alt,
    fun ind => ⟨c.arm_control no ha ht ind pic,c.canonical_control no ha ht ind pic⟩⟩

end ScaleArray

def ControlledObstruction (K : Knot) : Prop :=
  UniversalScales K ∧ ∀ L : Set (Set Space), L.Countable →
    ∃ A : ScaleArray K L, A.Pictures ∧ A.Controlled

theorem controlled_of_failure {K : Knot} (hits : ManyHits K (Option Bool))
    (no : ¬ HasTrefoilHexagon K) : ControlledObstruction K := by
  obtain ⟨u,arrays⟩ := cones_of_failure hits no
  refine ⟨u,fun L cl => ?_⟩
  obtain ⟨A,pic⟩ := arrays L cl
  exact ⟨A,pic,A.controlled no⟩

end
end Tame.Ray.Box
