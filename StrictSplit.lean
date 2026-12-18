module

public import IntervalReduction

@[expose] public section

/-!
# Both ray cutoffs stay inactive near a counted pair

Keep the strict displacement bounds from the compact family argument.
Together with the strict forward bounds they give the affine formulas
on an open neighborhood in the entire test space.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric Box Filter Topology
noncomputable section
variable {τ ρ σ w : ℝ}

/-- The two strict displacement estimates retained from `Family.ok`. -/
theorem uniform_strict_split (K : Knot) (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ (z : Base τ) (a b h j : Time) (l : LineParam) (κ : Time) (r s p μ : ℝ) (e f : Point),
      K.curve l.1 = second K z → Gaps z a b σ → σ ≤ |r-s| →
      r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z s →
      |increase K l z.1 h| < ε → |increase K l (z.1.val+z.2.val) j| < ε →
      |p| < ε → |μ| < ε → ‖e‖ < ε → ‖f‖ < ε →
      let A := first K z
      let U := travel K (z,h)
      let W := second K z
      let Z := K.curve (z.1.val+z.2.val+j.val)
      let u := direction K z
      change δ η A U W Z u (1-κ.val) 1 r p μ e = travel K (z,a) →
      change δ η A U W Z u κ.val (-1) s p μ f = travel K (z,b) →
      h.val < a.val ∧ z.2.val + j.val < b.val ∧
      2*δ < ahead A U W u (1-κ.val) ∧ 2*δ < ahead A U W u κ.val ∧
      sample δ A U W Z (1-κ.val) 1 r p μ e = travel K (z,a) ∧
      sample δ A U W Z κ.val (-1) s p μ f = travel K (z,b) ∧
      SeparatedTriples K ![A,U,travel K (z,a),W,Z,travel K (z,b)] ∧
      dist (sample δ A U W Z (1-κ.val) 1 r p μ e) (secant K z r) < η ∧
      dist (sample δ A U W Z κ.val (-1) s p μ f) (secant K z s) < η := by
  let F := allSplits τ
  have com := (compact_box K τ).inter_right (F.closed_marginSet K ht ρ σ)
  obtain ⟨δ,hd,all⟩ := F.remove_cutoffs K ht com
    (fun _ hx => F.valid_marginSet K ht hp hs hx.2)
  refine ⟨δ,hd,fun η hη => ?_⟩
  obtain ⟨ε₁,he₁,near⟩ := all η hη
  obtain ⟨ε₂,he₂,sepAll⟩ := F.separated_cutoffs K ht hd η com
    (fun _ hx => F.valid_marginSet K ht hp hs hx.2)
  let ε := min ε₁ ε₂
  have he : 0 < ε := lt_min he₁ he₂
  refine ⟨min 1 ε,lt_min one_pos he,?_⟩
  intro z a b h j l κ r s p μ e f anchor gaps sep hr hs' gr gs ga gw pp pm ee ff
  dsimp only
  intro red blue
  let x : Inputs τ := (((z,a,b),(h,j),l,κ),(r,s),(p,μ),e,f)
  have np : ‖p‖ < min 1 ε := by rwa [Real.norm_eq_abs]
  have nm : ‖μ‖ < min 1 ε := by rwa [Real.norm_eq_abs]
  have bounds : ‖((p,μ),e,f)‖ < min 1 ε :=
    max_lt (max_lt np nm) (max_lt ee ff)
  have unit : ((p,μ),e,f) ∈ closedBall (0 : Controls) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (lt_min_iff.mp bounds).1.le
  have hx : x ∈ box K τ ∩ F.marginSet K ρ σ :=
    ⟨⟨mem_univ _,⟨hr,hs'⟩,unit⟩,anchor,gaps,sep,gr,gs⟩
  have na : ‖increase K l z.1 h‖ < ε := by
    rw [Real.norm_eq_abs]
    exact (lt_min_iff.mp ga).2
  have nw : ‖increase K l (z.1.val+z.2.val) j‖ < ε := by
    rw [Real.norm_eq_abs]
    exact (lt_min_iff.mp gw).2
  have small : ‖F.controls K x‖ < ε :=
    max_lt (max_lt na nw) (lt_min_iff.mp bounds).2
  obtain ⟨good,eq⟩ := near x hx ⟨red,blue⟩ (lt_min_iff.mp small).1
  exact ⟨good.1,good.2.1,(lt_min_iff.mp good.2.2.1).1,
    (lt_min_iff.mp good.2.2.1).2,eq false,eq true,
    sepAll x hx ⟨red,blue⟩ (lt_min_iff.mp small).2,good.2.2.2 false,good.2.2.2 true⟩

def StrictAt (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (c η p μ : ℝ)
    (κ : Time) (E : Errors τ) (z : TestPoint τ) : Prop :=
  let x := z.1
  let A := first K x.1
  let U := travel K (x.1,offset hw hs x false)
  let W := second K x.1
  let Z := tip K x.1 (offset hw hs x true)
  let r := z.2.2.2.1
  let s := z.2.2.2.2
  dist (sample c A U W Z (1-κ.val) 1 r p μ (E false x r)) (secant K x.1 r) < η ∧
  dist (sample c A U W Z κ.val (-1) s p μ (E true x s)) (secant K x.1 s) < η

variable {K : Knot} {hw : 0 < w} {hs : w < 1/2} {c η p μ : ℝ} {κ : Time}
    {E : Errors τ} {z : TestPoint τ}

/-- The station can vary along with the frame. -/
private theorem eventually_station (ht : 0 < τ) (hc : 0 < c) (he : 0 < η)
    (ce : ∀ i, Continuous (E i).uncurry) (i : Bool) (r : TestPoint τ → ℝ)
    (hr : Continuous r)
    (clear : 2*c < ahead (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (direction K z.1.1) (leanU κ i))
    (near : dist (sample c (first K z.1.1) (travel K (z.1.1,offset hw hs z.1 false))
      (second K z.1.1) (tip K z.1.1 (offset hw hs z.1 true))
      (leanU κ i) (side i) (r z) p μ (E i z.1 (r z))) (secant K z.1.1 (r z)) < η) :
    ∀ᶠ y in 𝓝 z, pair K hw hs c η p μ κ E i y.1 (r y) =
      evalFrame (vertices K w y.1) p (nominal c μ κ i (vertices K w y.1) (r y) + E i y.1 (r y)) := by
  have v (j : Fin 4) : Continuous (fun y : TestPoint τ => vertices K w y.1 j) :=
    (continuous_apply j).comp ((vertices_continuous K w).comp continuous_fst)
  have d : Continuous (fun y : TestPoint τ => direction K y.1.1) :=
    (((v 2).sub (v 0)).norm.inv₀ fun y => norm_ne_zero_iff.mpr
      (secant_nonzero K ht y.1.1)).smul ((v 2).sub (v 0))
  have ca := ahead_cont (v 0) (v 1) (v 2) d (continuous_const (y := leanU κ i))
  have cv := sample_cont hc (v 0) (v 1) (v 2) (v 3)
    (continuous_const (y := leanU κ i)) (continuous_const (y := side i)) hr
    (continuous_const (y := p)) (continuous_const (y := μ))
    ((ce i).comp (continuous_fst.prodMk hr))
  have cd := cv.dist ((secant_continuous K ht).comp (continuous_fst.fst.prodMk hr))
  filter_upwards [continuousAt_const.eventually_lt (ca.continuousAt (x := z)) clear,
    (cd.tendsto z).eventually_lt_const near] with y hy hy'
  unfold pair
  refine (exact_change hc he hy.le hy'.le).trans ?_
  cases i
  · simp only [sample, leanU, side, Bool.false_eq_true, ↓reduceIte, model_red]
    rfl
  · simp only [sample, leanU, side, ↓reduceIte, model_blue]
    rfl

theorem StrictAt.eventually_pair (h : StrictAt K hw hs c η p μ κ E z)
    (ht : 0 < τ) (hc : 0 < c) (he : 0 < η) (ce : ∀ i, Continuous (E i).uncurry)
    (R : Realized K hw hs σ c p μ κ E z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :
    ∀ᶠ y in 𝓝 z,
      pair K hw hs c η p μ κ E false y.1 y.2.2.2.1 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ false (vertices K w y.1) y.2.2.2.1 + E false y.1 y.2.2.2.1) ∧
      pair K hw hs c η p μ κ E true y.1 y.2.2.2.2 =
        evalFrame (vertices K w y.1) p
          (nominal c μ κ true (vertices K w y.1) y.2.2.2.2 + E true y.1 y.2.2.2.2) :=
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce false
    (fun y => y.2.2.2.1) continuous_snd.snd.snd.fst R.clearRed h.1).and
  (eventually_station (z := z) (κ := κ) (p := p) (μ := μ) ht hc he ce true
    (fun y => y.2.2.2.2) continuous_snd.snd.snd.snd R.clearBlue h.2)

end
end Tame.Ray.Split
