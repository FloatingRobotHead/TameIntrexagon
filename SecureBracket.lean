module

public import Brackets
public import Mathlib.Topology.Order.Compact

/-!
# Persistence of a bracket under a small change of slope

Compactness controls the distance from the origin along the whole parameter
interval. Strict endpoint signs give an independent tolerance for the slope.
-/
@[expose] public section
namespace Tame.Directions
open Set

variable {a b : ℝ} {g h : ℝ → ℝ}

/-- The same two endpoints witness a bracket for all nearby slopes. Only
`g` needs to be continuous, since `h` is tested at those endpoints alone. -/
theorem Bracket.secure (br : Bracket (Icc a b) g h) (cg : ContinuousOn g (Icc a b))
    (_ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨u, hu, v, hv, hg, hn, hp⟩ := br
  obtain ⟨d, hd, hlow⟩ :=
    isCompact_uIcc.exists_forall_le' (cg.mono (uIcc_subset_Icc hu hv)) hg
  obtain ⟨δ, hδ, hδd⟩ := exists_between hd
  have gu := hg u left_mem_uIcc
  have gv := hg v right_mem_uIcc
  have tol : 0 < min (-(h u / g u)) (h v / g v) :=
    lt_min (neg_pos.mpr (div_neg_of_neg_of_pos hn gu)) (div_pos hp gv)
  refine ⟨δ, hδ, _, tol, ?_⟩
  intro k hk
  obtain ⟨ku, kv⟩ := lt_min_iff.mp hk
  refine ⟨u, hu, v, hv, fun t ht => sub_pos.mpr (hδd.trans_le (hlow t ht)), ?_, ?_⟩
  · apply sub_neg.mpr
    apply (div_lt_iff₀ gu).mp
    simpa only [neg_neg] using (abs_lt.mp ku).1
  · exact sub_pos.mpr ((lt_div_iff₀ gv).mp (abs_lt.mp kv).2)

/-- On the opposite half-ray the change of slope is still measured using `g`. -/
theorem Bracket.secure_neg (br : Bracket (Icc a b) (fun t => -g t) h)
    (cg : ContinuousOn g (Icc a b)) (ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => -g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨δ, hδ, ε, hε, H⟩ := br.secure cg.neg ch
  refine ⟨δ, hδ, ε, hε, fun k hk => ?_⟩
  simpa only [neg_mul_neg] using H (-k) (by rwa [abs_neg])

end Tame.Directions
