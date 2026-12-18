module

public import SweepTripleCases
public import SweepFlatAll

@[expose] public section

/-!
# The remaining two alternatives for actual mixed records

The off-axis alternative is impossible. Indeed a transverse limit
forces a straight neighborhood at the first anchor. The other cases
are the straight sequence and the collinear limiting frame.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

theorem Persistent.straight_or_collinear (h : Persistent A E rev x y s t)
    (no : ¬ HasTrefoilHexagon K) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Sample A E rev t y (p n) (z n)) →
      ScaleArray.Sweep.Straight (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)) (point K rev t) ∨
      ∃ r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)),
        transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)} := by
  filter_upwards [diagonal_cases A rev,h.coherent] with m cases' coh k p z sample
  have data := cases' k p z (fun n => ⟨(sample n).accurate,(sample n).pair.base,
    (sample n).pair.station,(sample n).pair.before,(sample n).pair.after⟩) (point K rev t)
  rcases data with straight|⟨r,flat|⟨off,away⟩⟩
  · exact Or.inl straight
  · exact Or.inr ⟨r,flat⟩
  obtain ⟨ψ,v,u,c⟩ := coh k p z sample r
  obtain ⟨i,hi⟩ := (c.flat_all h.mixed no off).exists
  exact (away i hi).elim

end
end Tame.Ray.Box.Mixed
