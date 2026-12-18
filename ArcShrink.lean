module

public import ArcLimit
public import NegativeStation

@[expose] public section

/-!
# Choosing the movable vertex on a shrinking planar subarc

The initial anchor may move. A fixed negative station, chosen sufficiently
close to the origin P, works for all late anchors bounded away from P.
-/
namespace Tame.Triangle
open Set Filter Topology

theorem trefoil_of_shrinking_arc
    {K : Knot} {H L X : Space →ₗ[ℝ] ℝ} {d w g p a₀ T D : ℝ}
    {a b e t r : ℕ → ℝ}
    (axis : AxisContact K.curve L X (K.curve p) w g 0)
    (hD : D < 0) (cv : Tendsto a atTop (𝓝 a₀))
    (ct : Tendsto t atTop (𝓝 T)) (cr : Tendsto r atTop (𝓝 0))
    (hV : 0 < L (K.curve a₀ - K.curve p)) (hVT : L (K.curve a₀ - K.curve p) < T)
    (ha : X (K.curve a₀ - K.curve p) = 0)
    (late : ∀ᶠ n in atTop, 0 < r n ∧
      r n * L (K.curve (a n) - K.curve p) < X (K.curve (a n) - K.curve p))
    (data : ∃ᶠ n in atTop,
      L (K.curve (e n) - K.curve p) ≤ D ∧ X (K.curve (e n) - K.curve p) = 0 ∧
      L (K.curve (b n) - K.curve p) = t n ∧ X (K.curve (b n) - K.curve p) = r n*t n ∧
      ∀ c ∈ uIoo a₀ (a n), ∀ f ∈ uIcc w g, SignedFive K H d ![e n,c,f,b n,p]) :
    HasTrefoilHexagon K := by
  obtain ⟨ε,hε,small⟩ := axis.deviation K.continuous (hV.trans hVT) D 0
  obtain ⟨u,hu,h⟩ := exists_between (lt_min hε zero_lt_one)
  have hy := mul_neg_of_pos_of_neg hu hD
  have cuts := small u ⟨hu,(lt_min_iff.mp h).1⟩ ct cr
  simp only [mul_zero] at cuts
  have choose := negative_station_eventually K.continuous hy cv ct hV hVT ha late
  obtain ⟨n,⟨le,xe,lg,xg,signs⟩,cut,c,hc,q,_,xv,yv,hv,vt,slice⟩ :=
    (data.and_eventually (cuts.and choose)).exists
  have sample : ArcSample K H L X d w g (e n) p c (b n) (L (K.curve c - K.curve p)) (t n) q (r n) :=
    ⟨rfl,xv,lg,xg,signs c hc⟩
  have lo := le.trans_lt hD
  have sep := le.trans_lt (show D < u*D by nlinarith [(lt_min_iff.mp h).2])
  refine sample.trefoil (u := u*D / L (K.curve (e n) - K.curve p))
    ⟨div_pos_of_neg_of_neg hy lo,(div_lt_iff_of_neg lo).mpr (by simpa using sep)⟩
    (div_mul_cancel₀ _ lo.ne) ?_ cut yv hv vt slice
  rw [xe,mul_zero]

end Tame.Triangle
