module

public import SweepTripleFinal
public import SweepStraightRecords

@[expose] public section

/-!
# The two remaining configurations on every diagonal

In the straight case, arbitrary finite labels (in particular which of
the two stations is active) can be held fixed across two sequences of
scales. The common positive endpoint does not move. The paired indices
have an exact dyadic scale ratio and a strictly interior slope ratio in
the limit. The collinear alternative concerns the limiting frame.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {E : PlaneEquation A.P}
    {rev : Bool} {x y s t : ℝ}

namespace Sweep

def Paired (A : ScaleArray K L) (m : ℕ) (z : ℕ → Triple) (P : Space) : Prop :=
  ∀ (α : Type) [Finite α] (color : ℕ → α) (X : Type) [PseudoMetricSpace X] (u : ℕ → X)
    (S : Set X), IsCompact S → (∀ᶠ n in atTop, u n ∈ S) → ∀ ε : ℝ, 0 < ε →
    ∃ (i k : ℕ → ℕ) (a : α) (g : ℕ) (d : ℝ) (l x : Space →ₗ[ℝ] ℝ),
      SpacedPairs color (A.μ m) (fun n => slope l x P (z n).V)
        (fun n => slope l x P (z n).G) i k a g d ∧
      (∀ᶠ n in atTop, dist (u (i n)) (u (k n)) < ε) ∧
      ∃ V T : ℝ, 0 < V ∧ V < T ∧
        Tendsto (fun n => l ((z (k n)).V-P)) atTop (𝓝 V) ∧
        Tendsto (fun n => l ((z (i n)).G-P)) atTop (𝓝 T) ∧
        Tendsto (fun n => x ((z (k n)).V-P)) atTop (𝓝 0) ∧
        Tendsto (fun n => x ((z (i n)).G-P)) atTop (𝓝 0)

def Remaining (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (m : ℕ) : Prop :=
  ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
    (∀ n, Sample A E rev t y (p n) (z n)) →
    let w := fun n => reading A rev (p n) (z n)
    (ScaleArray.Sweep.Straight (A.p m) rev (A.μ m) w (point K rev t) ∧ Paired A m w (point K rev t)) ∨
    ∃ r : Limit (A.p m) rev (A.μ m) w,
      transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}

end Sweep
open Sweep

theorem Persistent.remaining (h : Persistent A E rev x y s t)
    (rate : A.Reciprocal) (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, Remaining A E rev t y m := by
  filter_upwards [h.straight_or_collinear no] with m H k p z sample
  rcases H k p z sample with straight|collinear
  · refine Or.inl ⟨straight,?_⟩
    intro α _ color X _ u S compact mem ε he
    have fixed (n : ℕ) : (reading A rev (p n) (z n)).P = point K rev t := (sample n).pair.fixed
    obtain ⟨i,j,a,g,d,D,ind,pairs,_,close,_,bounds⟩ :=
      straight_records rate color fixed straight u compact mem he
    exact ⟨i,j,a,g,d,along D,across D ind,pairs,close,bounds⟩
  exact Or.inr collinear

end
end Tame.Ray.Box.Mixed
