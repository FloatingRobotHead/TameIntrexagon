module

public import ShapeAdjustedPick
public import ShapeReach

@[expose] public section

/-!
# Tests by vanishing physical displacements

A closed target records every possible limit of displaced solutions.
The fields may change direction as their size tends to zero. A component
is blocked if arbitrarily small fields remove it inside one fixed
open neighborhood.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

def Blocked (b : D.B) : Prop :=
  ∃ O : Set FourPoints, IsOpen O ∧ (∀ x ∈ connectedComponent b, x.val ∈ O) ∧
    ∀ ε : ℝ, 0 < ε → ∃ F : Field, (∀ i, Continuous (F i)) ∧
      (∀ i v r, r ∈ Icc 0 (lastStation K) → ‖F i (v,r)‖ ≤ ε) ∧
      ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∉ O

def tolerance (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

theorem tolerance_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity

def observedFrames (K : Knot) : Set FourPoints := {v | ∀ i, v i ∈ range K.curve}

theorem vertices_observed {τ w : ℝ} (x : FrameBase τ) : vertices K w x ∈ observedFrames K := by
  intro i
  exact ⟨_,clock_vertices K w x i⟩

structure Probe where
  target : Set D.S
  closed : IsClosed target
  F : ℕ → Field
  cont : ∀ j i, Continuous (F j i)
  bound : ∀ j i, ∀ v ∈ observedFrames K, ∀ r ∈ Icc 0 (lastStation K), ‖F j i (v,r)‖ ≤ tolerance j
  keep : ∀ (x : D.S) (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ),
    StrictMono φ → Tendsto z atTop (𝓝 x.val) →
    (∀ j, z j ∈ D.shifted (F (φ j)) 1) → x ∈ target

def blank : D.Probe :=
  ⟨univ,isClosed_univ,fun _ _ _ => 0,fun _ _ => continuous_const,fun j _ _ _ _ _ => by
    simpa only [norm_zero] using (tolerance_pos j).le,fun _ _ _ _ _ _ => trivial⟩

def survives (b : D.B) : Prop :=
  ∀ p : D.Probe, ∃ z : D.S, D.base z ∈ connectedComponent b ∧ z ∈ p.target

theorem survives_closed : IsClosed {b : D.B | D.survives b} := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  exact Continuation.universal_components_closed D.base D.base_cont
    (fun p : D.Probe => p.target) (fun p => p.closed)

theorem survives_unblocked {b : D.B} (survives : D.survives b) : ¬ D.Blocked b := by
  rintro ⟨O,op,inside,fields⟩
  choose F cf bound miss using fun j => fields _ (tolerance_pos j)
  let S := {x : D.S | (D.base x).val ∉ O}
  have closed : IsClosed S := op.isClosed_compl.preimage D.base_cont.subtype_val
  have keep : ∀ (x : D.S) (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ),
      StrictMono φ → Tendsto z atTop (𝓝 x.val) →
      (∀ j, z j ∈ D.shifted (F (φ j)) 1) → x ∈ S := by
    intro x φ z _ tz hit
    exact op.isClosed_compl.mem_of_tendsto
      (((vertices_continuous K D.w).tendsto x.val.1).comp tz.fst_nhds)
      (Eventually.of_forall fun j => miss (φ j) _ (hit j))
  let p : D.Probe := ⟨S,closed,F,cf,fun j i v _ r hr => bound j i v r hr,keep⟩
  obtain ⟨z,hz,out⟩ := survives p
  exact out (inside _ hz)

end
end Tame.Ray.Box.ConeTest
