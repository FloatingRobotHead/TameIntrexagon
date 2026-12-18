module

public import StrongAnchorArcs

@[expose] public section

/-!
# One test works for every common label at the anchor

Take a common positive threshold over the first sections of all anchor labels
before choosing the test. This handles every label with equal sections.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem Series.uniform_arcs (series : Series T R) (tiny : ArbitrarilySmall T) :
    ∃ m, ∀ P I, (P,I,I) ∈ strongLabels (R 0) → ∀ z : (R m).S,
      ((R m).base z).val ∈ labelFrames (P,I,I) →
        WithinIntervals K (R m).w z.val.1 I I ∧
        (∀ i, K.curve (timesOf (R m).hw (R m).hs z.val i) ∈ P) ∧
        SparseSix K (timesOf (R m).hw (R m).hs z.val) P := by
  letI : Fintype (strongLabels (R 0)) := (series.marked 0).strongLabels_finite.fintype
  let good (ε : ℝ) (q : ↥(strongLabels (R 0))) :=
    ∀ m, (∀ i, T m i < ε) → ∀ z : (R m).S,
      ((R m).base z).val ∈ labelFrames (q.val.1,q.val.2.1,q.val.2.1) →
        WithinIntervals K (R m).w z.val.1 q.val.2.1 q.val.2.1 ∧
        (∀ i, K.curve (timesOf (R m).hw (R m).hs z.val i) ∈ q.val.1) ∧
        SparseSix K (timesOf (R m).hw (R m).hs z.val) q.val.1
  have bound (q) : ∀ᶠ ε in 𝓝 (0:ℝ), good ε q := by
    obtain ⟨δ,pos,h⟩ := series.strong_arcs q.property.1 q.property.2.1
    filter_upwards [gt_mem_nhds pos] with ε small m low
    exact h m (fun i => (low i).trans small)
  obtain ⟨a,pos,all⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_all.mpr bound).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  obtain ⟨m,low⟩ := tiny a pos
  exact ⟨m,fun P I h => all ⟨(P,I,I),h⟩ m low⟩

end
end Tame.Ray.Box
