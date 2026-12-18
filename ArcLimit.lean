module

public import ArcSample
public import AxisContact
public import DeviationSlice

@[expose] public section

/-!
# Two ways to realize the strict crossing

No finiteness of the contact set is needed. In the straight case the
stations may converge to the limiting station from either direction.
-/
namespace Tame.Triangle
open Set Filter Topology
variable {K : Knot} {H L X : Space →ₗ[ℝ] ℝ} {d w g e p V T δ : ℝ}
  {a b v t q r : ℕ → ℝ}

theorem trefoil_of_deviation
    (axis : AxisContact K.curve L X (K.curve p) w g 0)
    (hV : 0 < V) (hVT : V < T)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (cq : Tendsto q atTop (𝓝 0)) (cr : Tendsto r atTop (𝓝 0))
    (samples : ∃ᶠ n in atTop,
      ArcSample K H L X d w g e p (a n) (b n) (v n) (t n) (q n) (r n) ∧
      0 < (q n-r n)*X (K.curve e - K.curve p)) :
    HasTrefoilHexagon K := by
  obtain ⟨i,mi,hi⟩ := extraction_of_frequently_atTop samples
  have ci := mi.tendsto_atTop
  have hx : X (K.curve e - K.curve p) ≠ 0 := by
    intro eq
    have hp := (hi 0).2
    rw [eq,mul_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨ε,hε,small⟩ := axis.deviation K.continuous (hV.trans hVT)
    (L (K.curve e - K.curve p)) (X (K.curve e - K.curve p))
  obtain ⟨u,hu,le,_,s⟩ := deviation_slice (ℓ := L (K.curve e - K.curve p))
    hV hVT hx (cv.comp ci) (ct.comp ci) (cq.comp ci) (cr.comp ci)
    (Eventually.of_forall fun n => (hi n).2) hε
  obtain ⟨n,⟨hy,hv,ht,hs⟩,cut⟩ :=
    (s.and (small u ⟨hu.1,le⟩ (ct.comp ci) (cr.comp ci))).exists
  exact (hi n).1.trefoil hu rfl rfl cut hy hv ht hs

theorem trefoil_of_ratio
    (axis : AxisContact K.curve L X (K.curve p) w g V)
    (le : L (K.curve e - K.curve p) = V) (xe : X (K.curve e - K.curve p) = 0)
    (hV : 0 < V) (hVT : V < T) (hd : 0 < δ)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (cr : Tendsto r atTop (𝓝 0))
    (rat : ∀ᶠ n in atTop, 0 < r n ∧ δ < q n / r n ∧ q n / r n < 1)
    (samples : ∃ᶠ n in atTop, ArcSample K H L X d w g e p (a n) (b n) (v n) (t n) (q n) (r n)) :
    HasTrefoilHexagon K := by
  obtain ⟨y,cy,ly,s⟩ := exists_ratio_slice hV hVT hd cv ct rat
  have cuts := axis.cuts K.continuous cy (tendsto_const_nhds (x := (0:ℝ))) ct cr hVT
  obtain ⟨n,h,⟨pos,hy,hv,ht,hs⟩,cut⟩ := (samples.and_eventually (s.and cuts)).exists
  refine h.trefoil (u := y n / V) ⟨div_pos pos hV,(div_lt_one hV).mpr (ly n)⟩ ?_ ?_
    cut hy hv ht hs
  · rw [le,div_mul_cancel₀ _ hV.ne']
  · rw [xe,mul_zero]

end Tame.Triangle
