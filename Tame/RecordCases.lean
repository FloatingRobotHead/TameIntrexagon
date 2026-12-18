module

public import Tame.Slide
public import Tame.Identified
public import Tame.SupportPlanes
public import Tame.SupportRecord

@[expose] public section

/-!
# Where a two-hit configuration can lie

The separation and collinearity tests below only involve the original
points. In particular, neither test asks for a choice of normal or plane.
-/
namespace Tame.Lift
open Set Model
noncomputable section

def OnLine (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∀ r, K.curve (t r) - K.curve (t 0) ∈ Submodule.span ℝ {K.curve (t 1) - K.curve (t 0)}

def Separate (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    K.curve (t k) - K.curve (t i) ∈ Submodule.span ℝ {K.curve (t j) - K.curve (t i)} →
    let L := {x : Space | x ∈ range K.curve ∧
      x - K.curve (t i) ∈ Submodule.span ℝ {K.curve (t j) - K.curve (t i)}}
    ¬ (connectedComponentIn L (K.curve (t i)) = connectedComponentIn L (K.curve (t j)) ∧
       connectedComponentIn L (K.curve (t i)) = connectedComponentIn L (K.curve (t k)))

variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

theorem Record.noTriple_of_separate (sep : Separate K R.t) : R.NoTriple := by
  intro i j k ij ik jk
  obtain ⟨u,rfl⟩ := cyclicIndex_bijective.surjective i
  obtain ⟨z,rfl⟩ := cyclicIndex_bijective.surjective j
  obtain ⟨s,rfl⟩ := cyclicIndex_bijective.surjective k
  simp only [Record.lineSection,Record.Axis,R.at_time]
  exact sep u z s (fun h => ij (congrArg _ h)) (fun h => ik (congrArg _ h))
    (fun h => jk (congrArg _ h))

theorem Record.axis_of_not_transverse {i j k : Fin 6} (ij : i ≠ j)
    (fail : ¬ Transverse R.P R.n i j k) : R.P k - R.P i ∈ R.Axis i j := by
  let M := Submodule.span ℝ {R.P j - R.P i, R.n}
  have mn : R.n ∈ M := Submodule.subset_span (by simp)
  have dim : 1 < Module.finrank ℝ M := by
    have nj : R.P j - R.P i ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
    rw [← finrank_span_singleton (K := ℝ) nj]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro eq
    rw [← eq] at mn
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mn
    apply_fun R.H at hc
    simp [R.unit,R.plane] at hc
  let F := Submodule.span ℝ {R.P j - R.P i, R.P k - R.P i, R.n}
  change F ≠ ⊤ at fail
  have le : M ≤ F := Submodule.span_mono (by simp [Set.insert_subset_iff])
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr fail)
  rw [finrank_top, finrank_euclideanSpace_fin] at strict
  have bound := Submodule.finrank_mono le
  have eq : M = F := Submodule.eq_of_le_of_finrank_eq le (by omega)
  have hm : R.P k - R.P i ∈ M := by rw [eq]; exact Submodule.subset_span (by simp)
  obtain ⟨c,d,h⟩ := Submodule.mem_span_pair.mp hm
  have d0 := congrArg R.H h
  simp [R.unit,R.plane] at d0
  rw [d0, zero_smul, add_zero] at h
  exact Submodule.mem_span_singleton.mpr ⟨c,h⟩

theorem Record.onLine_of_not_rank (low : ¬ R.RankTwo) : OnLine K R.t := by
  intro r
  have diff : cyclicIndex 0 ≠ cyclicIndex 1 := cyclicIndex_bijective.injective.ne (by decide)
  have mem := R.axis_of_not_transverse (k := cyclicIndex r) diff (fun h => low ⟨_,_,_,h⟩)
  simpa only [Record.Axis,R.at_time] using mem

theorem Record.support_if_few (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (few : R.AtMostTwoSided) :
    ∃ P ∈ Support.planes K, ∀ i, K.curve (R.t i) ∈ P := by
  refine ⟨{x | R.H x = R.a}, R.support_plane hb.ne' hd.ne' sec rank few, ?_⟩
  intro i
  rw [← R.at_time]
  exact R.plane _

end
end Tame.Lift
