module

public import SweepOuterExtract
public import SweepTripleRaw

@[expose] public section

/-!
# From the raw alternating tests to a single limiting secant

Only the zeroth middle index is used. The outer indices need not be
consecutive or strictly increasing. All choices of raw witnesses are made
before extraction. No sign or nondegeneracy assumption on the rear chord
is needed.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem outer_limit (rev : Bool) :
    ∃ M : ℕ, ∀ j : ℕ → ℕ, Tendsto j atTop atTop → (∀ i, M ≤ j i) →
      ∀ (k : ℕ → ℕ) (p z : ∀ i, (A.test (j i) 0 (k i)).S),
      (∀ i, accurate A (j i) 0 (k i) ∧
        (A.test (j i) 0 (k i)).base (p i) = (A.test (j i) 0 (k i)).base (z i) ∧
        A.mark (p i) (!rev) = A.mark (z i) (!rev) ∧
        A.mark (p i) rev < A.mark (p i) (!rev) ∧ A.mark (z i) (!rev) < A.mark (z i) rev) →
      Nonempty (OuterLimit (fun i => A.p (j i)) rev (fun i => A.μ (j i) 0)
        (fun i => reading A rev (p i) (z i))) := by
  obtain ⟨d,hd,long⟩ := longitudinal_bound A
  obtain ⟨M,hM⟩ := eventually_atTop.mp long
  refine ⟨M,?_⟩
  intro j hj late k p z valid
  have cp : Tendsto (fun i => A.p (j i)) atTop (𝓝 0) := A.p_zero.comp hj
  have cm : Tendsto (fun i => A.μ (j i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze cp ?_ ?_
    · exact fun i => (A.sizes (j i) 0).2.2.1.le
    intro i
    obtain ⟨_,_,pos,lt,_⟩ := A.sizes (j i) 0
    linarith
  refine outer_extract (u := A.upper) (knot_compact K) hd A.margin_pos
    (fun i => (A.sizes (j i) 0).2.2.1) cm cp ?_
  intro i
  obtain ⟨ok,base,station,before,after⟩ := valid i
  exact valid_reading A rev (p i) (z i) (hM (j i) (late i) 0 (k i) (z i))
    ok base station before after

end
end Tame.Ray.Box.ScaleArray.Sweep
