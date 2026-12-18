module

public import PairSpace
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# A continuous modulus for one-sided constraints on compact data

Given f ≥ 0 with f = 0 implying g ≤ 0, we bound g by a continuous
nondecreasing function of f vanishing at zero. Each point contributes
a truncated linear ramp. Its amplitude vanishes at a zero denominator.
-/
namespace Tame.PairArc
open Set Filter Topology
noncomputable section
variable {A : Type*} [TopologicalSpace A]

private def ramp (f g : A → ℝ) (r : ℝ) (a : A) :=
  max (g a) 0 * min (1:ℝ) (max r 0 / f a)

private theorem ramp_cont {f g : A → ℝ} (cf : Continuous f) (cg : Continuous g)
    (nn : ∀ a, 0 ≤ f a) (zero : ∀ a, f a = 0 → g a ≤ 0) :
    Continuous (Function.uncurry (ramp f g)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases eq : f p.2 = 0
  · have lim : Tendsto (fun q : ℝ × A => max (g q.2) 0) (𝓝 p) (𝓝 0) := by
      have h := ((cg.comp (@continuous_snd ℝ A _ _)).max (continuous_const (y := (0:ℝ)))).continuousAt (x := p)
      simpa only [ContinuousAt,Function.comp_apply,max_eq_right (zero _ eq)] using h
    unfold ContinuousAt
    change Tendsto _ _ (𝓝 (ramp f g p.1 p.2))
    rw [show ramp f g p.1 p.2 = 0 by simp [ramp,eq]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
    · intro q
      exact mul_nonneg (le_max_right _ _) (le_min zero_le_one
        (div_nonneg (le_max_right _ _) (nn _)))
    · intro q
      exact mul_le_of_le_one_right (le_max_right _ _) (min_le_left _ _)
  exact ((cg.continuousAt.comp continuousAt_snd).max continuousAt_const).mul
    (continuousAt_const.min ((continuousAt_fst.max continuousAt_const).div
      (cf.continuousAt.comp continuousAt_snd) eq))

theorem continuous_majorant [CompactSpace A] [Nonempty A] {f g : A → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (nn : ∀ a, 0 ≤ f a) (zero : ∀ a, f a = 0 → g a ≤ 0) :
    ∃ w : ℝ → ℝ, Continuous w ∧ Monotone w ∧ w 0 = 0 ∧ ∀ a, g a ≤ w (f a) := by
  let w (r : ℝ) := sSup (ramp f g r '' univ)
  have c := ramp_cont cf cg nn zero
  have b (r) : BddAbove (ramp f g r '' univ) :=
    (isCompact_univ.image (c.comp (continuous_const.prodMk continuous_id))).bddAbove
  refine ⟨w,isCompact_univ.continuous_sSup (f := ramp f g) c,?_,?_,?_⟩
  · intro r s rs
    refine csSup_le (univ_nonempty.image _) ?_
    rintro _ ⟨a,_,rfl⟩
    refine le_trans ?_ (le_csSup (b s) (mem_image_of_mem _ (mem_univ a)))
    exact mul_le_mul_of_nonneg_left (min_le_min_left _
      (div_le_div_of_nonneg_right (max_le_max rs le_rfl) (nn _))) (le_max_right _ _)
  · have h : ramp f g 0 = fun _ => (0:ℝ) := by funext a; simp [ramp]
    simp [w,h]
  · intro a
    refine le_trans ?_ (le_csSup (b (f a)) (mem_image_of_mem _ (mem_univ a)))
    rcases (nn a).eq_or_lt with e|lt
    · simpa [ramp,e.symm] using zero a e.symm
    simp [ramp,max_eq_left lt.le,div_self lt.ne']

end
end Tame.PairArc
