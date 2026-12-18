module

public import Tame.KnotRay
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Chord lengths on a regular periodic curve

On the diagonal the strict derivative supplies a two-point estimate.
Off the diagonal, the embedding condition gives a positive chord length.
A directed open cover combines these bounds on one compact period.
-/
set_option maxHeartbeats 2000000

namespace Tame
open Set Filter Topology
noncomputable section

private theorem chord_diagonal {K : Knot} (h : ContDiff ℝ 1 K.curve)
    (x : ℝ) (nz : deriv K.curve x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (x,x),
      c * |p.1 - p.2| ≤ dist (K.curve p.1) (K.curve p.2) := by
  have strict : HasStrictDerivAt K.curve (deriv K.curve x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall fun y => (h.differentiable_one y).hasDerivAt)
      h.continuous_deriv_one.continuousAt
  have pos : 0 < ‖deriv K.curve x‖ / 2 := half_pos (norm_pos_iff.mpr nz)
  refine ⟨_,pos,?_⟩
  filter_upwards [strict.hasStrictFDerivAt.isLittleO.bound pos] with p hp
  change ‖K.curve p.1 - K.curve p.2 - (p.1 - p.2) • deriv K.curve x‖ ≤
    ‖deriv K.curve x‖ / 2 * ‖p.1 - p.2‖ at hp
  have lower := norm_sub_norm_le ((p.1 - p.2) • deriv K.curve x)
    (K.curve p.1 - K.curve p.2)
  rw [norm_sub_rev ((p.1 - p.2) • deriv K.curve x), norm_smul] at lower
  rw [dist_eq_norm,← Real.norm_eq_abs]
  linarith

theorem regular_chords {K : Knot} (h : ContDiff ℝ 1 K.curve) (nz : ∀ x, deriv K.curve x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, |x-y| ≤ 1/2 →
      c * |x-y| ≤ dist (K.curve x) (K.curve y) := by
  let S : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc (-1) 2) ∩ {p | |p.1-p.2| ≤ 1/2}
  have compact : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
  let U (c : Ioi (0:ℝ)) := interior {p : ℝ × ℝ |
    c.val * |p.1 - p.2| ≤ dist (K.curve p.1) (K.curve p.2)}
  have cover : S ⊆ ⋃ c, U c := by
    rintro ⟨x,y⟩ ⟨_,d⟩
    apply mem_iUnion.mpr
    by_cases eq : x = y
    · subst y
      obtain ⟨c,hc,hb⟩ := chord_diagonal h x (nz x)
      exact ⟨⟨c,hc⟩,mem_interior_iff_mem_nhds.mpr hb⟩
    have le : |x-y| ≤ 1/2 := d
    have pos : 0 < dist (K.curve x) (K.curve y) := by
      apply dist_pos.mpr
      obtain ⟨l,u⟩ := abs_le.mp le
      rcases lt_or_gt_of_ne eq with h|h
      · exact Ray.knot_distinct K h (by linarith)
      exact (Ray.knot_distinct K h (by linarith)).symm
    let c := dist (K.curve x) (K.curve y)
    have lt : c * |x-y| < dist (K.curve x) (K.curve y) :=
      mul_lt_of_lt_one_right pos (by linarith)
    refine ⟨⟨c,pos⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,y),
        c * |p.1 - p.2| < dist (K.curve p.1) (K.curve p.2) :=
      (isOpen_lt (continuous_const.mul (continuous_fst.sub continuous_snd).abs)
        ((K.continuous.comp continuous_fst).dist (K.continuous.comp continuous_snd))).mem_nhds lt
    exact near.mono (fun _ e => e.le)
  have mono {a b : Ioi (0:ℝ)} (le : a.val ≤ b.val) : U b ⊆ U a :=
    interior_mono fun p hp => (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans hp
  have directed : Directed (· ⊆ ·) U := by
    intro a b
    exact ⟨⟨min a.val b.val,lt_min (show 0 < a.val from a.property) (show 0 < b.val from b.property)⟩,
      mono (min_le_left _ _),mono (min_le_right _ _)⟩
  obtain ⟨c,hc⟩ := compact.elim_directed_cover U (fun _ => isOpen_interior) cover directed
  refine ⟨c.val,c.property,fun x y d => ?_⟩
  let j := ⌊x⌋
  have hx : x - j ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hy : y - j ∈ Icc (-(1:ℝ)) 2 := by
    obtain ⟨l,u⟩ := abs_le.mp d
    constructor <;> linarith [hx.1,hx.2]
  have sub : (x-j) - (y-j) = x-y := by ring
  have hp : (x-j,y-j) ∈ S := ⟨⟨hx,hy⟩,show |(x-j)-(y-j)| ≤ 1/2 by rwa [sub]⟩
  have hb := hc hp
  change (x-j,y-j) ∈ interior {p : ℝ × ℝ | c.val * |p.1 - p.2| ≤
    dist (K.curve p.1) (K.curve p.2)} at hb
  have bound := interior_subset hb
  change c.val * |(x-j)-(y-j)| ≤ dist (K.curve (x-j)) (K.curve (y-j)) at bound
  have shift (t : ℝ) : K.curve (t-j) = K.curve t := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := t) j
  rwa [sub,shift,shift] at bound

end
end Tame
