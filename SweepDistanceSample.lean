module

public import Tame.ColorPair

@[expose] public section

/-!
# Stability of the station measured from the rear vertex

At zero displacement the station is exactly the distance to W if the
denominator cutoff is inactive. Small perturbations preserve this estimate
uniformly on the compact set of possible frames, lean parameters and stations.
-/

namespace Tame.Ray.Split
open Set Topology
noncomputable section

theorem sweep_sample (K : Knot) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : Fin 4 → Space), (∀ j, v j ∈ range K.curve) →
      ∀ k ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc 0 (lastStation K),
      c ≤ ‖vector (v 0) (v 1) (v 2) k‖ →
      ∀ p μ : ℝ, ∀ e : Model.Point, |p| < δ → |μ| < δ → ‖e‖ < δ →
      |r - dist (sample c (v 0) (v 1) (v 2) (v 3) k s r p μ e) (v 2)| < ε := by
  let X := (Fin 4 → Space) × ℝ × ℝ × ℝ
  let Y := ℝ × ℝ × Model.Point
  let B : Set (Fin 4 → Space) := {v | ∀ j, v j ∈ range K.curve}
  have cb : IsCompact B := isCompact_pi_infinite fun _ => knot_compact K
  let D : Set X := B ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc 0 (lastStation K)
  have cd : IsCompact D := cb.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (x : X × Y) := sample c (x.1.1 0) (x.1.1 1) (x.1.1 2) (x.1.1 3)
    x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2
  have cv (j : Fin 4) : Continuous (fun x : X × Y => x.1.1 j) :=
    (continuous_apply j).comp continuous_fst.fst
  have cf : Continuous f := sample_cont hc (cv 0) (cv 1) (cv 2) (cv 3)
    continuous_fst.snd.fst continuous_fst.snd.snd.fst continuous_fst.snd.snd.snd
    continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
  let N : Set (X × Y) := {x | dist (f (x.1,0)) (f x) < ε}
  have op : IsOpen N := isOpen_lt
    ((cf.comp (continuous_fst.prodMk (continuous_const (y := (0 : Y))))).dist cf) continuous_const
  have sub : D ×ˢ ({0} : Set Y) ⊆ N := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    change dist (f (x,0)) (f (x,0)) < ε
    simpa only [dist_self] using he
  obtain ⟨U,V,_,vo,u,z,h⟩ := generalized_tube_lemma cd isCompact_singleton op sub
  obtain ⟨δ,pos,small⟩ := Metric.eventually_nhds_iff.mp
    (vo.eventually_mem (z (mem_singleton (0 : Y))))
  refine ⟨δ,pos,?_⟩
  intro v hv k hk s hs r hr clear p μ e hp hm hE
  have mem : (p,μ,e) ∈ V := small (by
    rw [dist_zero_right]
    exact max_lt hp (max_lt hm hE))
  have near : dist (sample c (v 0) (v 1) (v 2) (v 3) k s r 0 0 0)
      (sample c (v 0) (v 1) (v 2) (v 3) k s r p μ e) < ε :=
    h (a := ((v,k,s,r),(p,μ,e))) ⟨u ⟨hv,hk,hs,hr⟩,mem⟩
  have e0 : dist (sample c (v 0) (v 1) (v 2) (v 3) k s r 0 0 0) (v 2) = r := by
    rw [sample_zero,dist_eq_norm,add_sub_cancel_left,max_eq_right clear,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.1 (norm_nonneg _)),
      div_mul_cancel₀ _ (hc.trans_le clear).ne']
  have hdist := abs_dist_sub_le (sample c (v 0) (v 1) (v 2) (v 3) k s r 0 0 0)
      (sample c (v 0) (v 1) (v 2) (v 3) k s r p μ e) (v 2)
  rw [e0] at hdist
  exact hdist.trans_lt near

end
end Tame.Ray.Split
