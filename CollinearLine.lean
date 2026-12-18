module

public import CollinearExit

@[expose] public section

/-!
# When a collinear bracket forces a straight subarc

For a middle contact in a planar neighborhood and admissible anchors on
both sides, the transverse coordinate must vanish throughout a neighborhood.
Consequently the axis is on the countable list of straight subarc lines.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle Mixed
variable {K : Knot} {J : Set (Set Space)} {A : ScaleArray K J}
  {E : PlaneEquation A.P} {rev : Bool} {L X : Space →ₗ[ℝ] ℝ}
  {w g p a b : ℝ}

def BothAnchors (K : Knot) (A : ScaleArray K J) (E : PlaneEquation A.P)
    (X : Space →ₗ[ℝ] ℝ) (w g p a b : ℝ) : Prop :=
  (∃ e, Anchor K A E w g p a b e ∧ 0 < X (K.curve e - K.curve p)) ∧
  (∃ e, Anchor K A E w g p a b e ∧ X (K.curve e - K.curve p) < 0)

theorem collinear_straight (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (h : Collinear A E L X w g p a b) (ha : BothAnchors K A E X w g p a b)
    (on : K.curve a ∈ A.P) (inactive : K.curve a ∉ K.activeImage A.P) :
    ∀ᶠ u in 𝓝 a, K.curve u ∈ A.P ∧ X (K.curve u - K.curve p) = 0 := by
  have hp : IsClosed A.P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at inactive
  have inside : a ∈ interior (K.curve ⁻¹' A.P) := by_contra (fun o => inactive ⟨on,o⟩)
  have side (e) (he : Anchor K A E w g p a b e) :
      ∀ᶠ u in 𝓝 a, ¬ (E.H (K.curve u) = E.d ∧
        0 < X (K.curve u - K.curve p) * X (K.curve e - K.curve p)) := by
    by_contra bad
    exact no (mix.collinear_move h he bad)
  obtain ⟨⟨e,he,pe⟩,⟨f,hf,nf⟩⟩ := ha
  filter_upwards [mem_interior_iff_mem_nhds.mp inside,side e he,side f hf] with u hu le lf
  refine ⟨hu,?_⟩
  have eq : E.H (K.curve u) = E.d := by
    change K.curve u ∈ A.P at hu
    rw [E.plane] at hu
    exact hu
  exact le_antisymm (le_of_not_gt fun pos => le ⟨eq,mul_pos pos pe⟩)
    (le_of_not_gt fun neg => lf ⟨eq,mul_pos_of_neg_of_neg neg nf⟩)

theorem collinear_listed (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K)
    (h : Collinear A E L X w g p a b) (ha : BothAnchors K A E X w g p a b)
    (on : K.curve a ∈ A.P) (inactive : K.curve a ∉ K.activeImage A.P)
    {l : LineParam} (axis : ∀ z ∈ A.P, X (z - K.curve p) = 0 → z ∈ through K l) :
    through K l ∈ rationalLines K := by
  have near := mix.collinear_straight no h ha on inactive
  obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp near
  apply rational_of_arc K l (show a < a + ε/2 by linarith)
  intro u hu
  have mem : u ∈ Metric.ball a ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  exact axis _ (small mem).1 (small mem).2

end Tame.Ray.Box.MixedEnds
