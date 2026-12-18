module

public import SweepTripleBounds
public import SweepTripleRaw
public import SweepTripleCoordinates

@[expose] public section

/-!
# Exhaustive alternatives for a diagonal of actual tests

The mixed-scale straight case uses the full sequence. In the other two
cases the returned limit indexes that same original sequence, and every
subsequent extraction preserves the off-axis condition.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}

def Limit.refineAlong (s : Limit p b μ z) {ψ : ℕ → ℕ} (mono : StrictMono ψ) :
    Limit p b μ z :=
  let h := s.tracks
  let top := mono.tendsto_atTop
  ⟨s.φ ∘ ψ,s.mono.comp mono,s.A,s.W,s.Z,s.a,s.v,s.g,s.ca.comp top,s.cw.comp top,
    s.cz.comp top,s.nonzero,s.order,⟨fun i => h.approx (ψ i),fun i => h.pos (ψ i),
      h.small.comp top,h.anchor.comp top,h.axis.comp top,h.transverse.comp top,
      h.first.comp top,h.middle.comp top,h.last.comp top⟩⟩

def Exceptions (p : ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) (P : Space) : Prop :=
  ∃ s : Limit p b μ z,
    let U := longitudinal s.A s.W s.Z p
    let T := transverse s.W s.Z b
    T ∈ Submodule.span ℝ {U} ∨
    (T ∉ Submodule.span ℝ {U} ∧ ∀ i, P - (z (s.φ i)).A ∉ Submodule.span ℝ {U})

theorem limit_cases (P : Space)
    (sub : ∀ φ : ℕ → ℕ, StrictMono φ → Nonempty (Limit p b (μ ∘ φ) (z ∘ φ))) :
    Straight p b μ z P ∨ Exceptions p b μ z P := by
  classical
  refine or_iff_not_imp_left.mpr ?_
  intro fail
  unfold Straight at fail
  push Not at fail
  obtain ⟨φ,hφ,none⟩ := fail
  obtain ⟨r⟩ := sub φ hφ
  let s : Limit p b μ z := ⟨φ ∘ r.φ,hφ.comp r.mono,r.A,r.W,r.Z,r.a,r.v,r.g,r.ca,r.cw,
    r.cz,r.nonzero,r.order,r.tracks⟩
  by_cases flat : transverse r.W r.Z b ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p}
  · exact ⟨s,Or.inl flat⟩
  have often : ∃ᶠ i in atTop, P - (z (φ (r.φ i))).A ∉
      Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
    simpa using none r flat
  obtain ⟨ψ,mono,away⟩ := extraction_of_frequently_atTop often
  exact ⟨s.refineAlong mono,Or.inr ⟨flat,away⟩⟩

variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem diagonal_cases (rev : Bool) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, accurate A m n (k n) ∧
        (A.test m n (k n)).base (p n) = (A.test m n (k n)).base (z n) ∧
        A.mark (p n) (!rev) = A.mark (z n) (!rev) ∧
        A.mark (p n) rev < A.mark (p n) (!rev) ∧ A.mark (z n) (!rev) < A.mark (z n) rev) →
      ∀ P : Space, Straight (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)) P ∨
        Exceptions (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)) P := by
  obtain ⟨d,hd,long⟩ := longitudinal_bound A
  filter_upwards [long] with m hm k p z valid P
  apply limit_cases
  intro φ mono
  refine extract (u := A.upper) (knot_compact K) hd A.margin_pos
    (fun n => (A.sizes m (φ n)).2.2.1) ((A.μ_zero m).comp mono.tendsto_atTop) ?_
  intro n
  obtain ⟨ok,base,station,before,after⟩ := valid (φ n)
  exact valid_reading A rev (p (φ n)) (z (φ n)) (hm _ _ _) ok base station before after

end
end Tame.Ray.Box.ScaleArray.Sweep
