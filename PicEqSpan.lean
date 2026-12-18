module

public import PicEqOrder
public import PlanarPentagon

@[expose] public section

/-! A limiting frame that does not collapse to a line supplies the span
needed for the strict pentagon test, for any off-plane marker. -/
namespace Tame.Ray.Box
noncomputable section

private theorem span_pentagon {E F G M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (he : H E = d) (hf : H F = d) (hg : H G = d) (off : H M ≠ d)
    (ne : G ≠ F) (non : E ∉ axisLine F (G-F)) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let W := Submodule.span ℝ {M-E,F-E,G-E}
  let V := W ⊓ H.ker
  have f : F-E ∈ V := ⟨Submodule.subset_span (by simp), by simp [hf,he]⟩
  have g : G-E ∈ V := ⟨Submodule.subset_span (by simp), by simp [hg,he]⟩
  have gf : G-F ∈ V := by simpa only [sub_sub_sub_cancel_right] using V.sub_mem g f
  have ef : E-F ∈ V := by simpa only [neg_sub] using V.neg_mem f
  have small : Submodule.span ℝ {G-F} < V := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr gf)) ?_
    intro eq
    apply non
    change E-F ∈ Submodule.span ℝ {G-F}
    rwa [eq]
  have large : V < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have mem : M-E ∈ V := by rw [eq]; exact Submodule.subset_span (by simp)
    exact off (by simpa [he,sub_eq_zero] using mem.2)
  have dim₁ := Submodule.finrank_lt_finrank_of_lt small
  rw [finrank_span_singleton (K := ℝ) (sub_ne_zero.mpr ne)] at dim₁
  have dim₂ := Submodule.finrank_lt_finrank_of_lt large
  change W = ⊤
  by_contra ht
  have dim₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,finrank_euclideanSpace_fin] at dim₃
  omega

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem rank_two {rev : Bool} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev)) (ne : ¬ c.exception) :
    Triangle.StrictAt (K.curve ∘ fiveTimes c.t rev) M := by
  have on (j) : H (K.curve (c.t j)) = d := by
    have h := c.on_plane j
    rw [eqn] at h
    exact h
  obtain ⟨diff,fg,gf⟩ := c.line_cases.resolve_left ne
  refine ⟨pen,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  cases rev
  · exact span_pentagon (on 0) (on 3) (on 4) off diff fg
  · exact span_pentagon (on 0) (on 4) (on 3) off diff.symm gf

end ScaleArray.Cluster
end
end Tame.Ray.Box
