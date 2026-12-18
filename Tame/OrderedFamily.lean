module

public import Tame.SixTimes
public import Tame.SeparateSplit
public import Tame.SmallModel
public import Tame.Glue

@[expose] public section

/-!
# Ordered, separated model configurations on the original curve

All six vertices lie on the given embedding. The model, the perturbation
allowance and both gap bounds are fixed before the two weights, levels
and changes to the model coordinates are specified.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

variable {τ w : ℝ}

def orderedTimes (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (a b : Time) :=
  six x.1 a b (offset hw hw' x false) (offset hw hw' x true)

/-- Information retained at a solution, even when the model projection
has deficient rank. -/
structure Realized (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (σ c p μ : ℝ)
    (κ : Time) (E : Errors τ) (x : FrameBase τ) (a b : Time) (r s : ℝ) : Prop where
  gaps : Gaps x.1 a b σ
  apart : σ ≤ |r-s|
  redRange : r ∈ Icc 0 (lastStation K)
  blueRange : s ∈ Icc 0 (lastStation K)
  clearRed : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) (1-κ.val)
  clearBlue : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) κ.val
  fit :
    let A := first K x.1
    let U := travel K (x.1,offset hw hw' x false)
    let W := second K x.1
    let B := station c A U W (1-κ.val) r
    let D' := station c A U W κ.val s
    Fit K (orderedTimes hw hw' x a b) p B D'
      (V μ κ.val B + E false x r) (D μ κ.val D' + E true x s)

set_option maxHeartbeats 1200000 in
theorem ordered_family (K : Knot) (exterior : SignedTests K) :
    ∃ (τ σ c p μ : ℝ) (κ : Time) (ν H : ℝ),
      0 < τ ∧ τ < 1/4 ∧ 0 < σ ∧ 0 < c ∧ 0 < p ∧ 0 < μ ∧
      κ.val ∈ Ioo 0 (1/2) ∧ 0 < ν ∧ 0 < H ∧
      ∀ lo : ℝ, 0 < lo → lo ≤ H →
      ∃ (w : ℝ) (hw : 0 < w) (hw' : w < 1/2),
      ∀ E : Errors τ, (∀ i, Continuous (E i).uncurry) →
        (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) →
        (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) →
      ∀ C : Bool → FrameBase τ → ℝ, (∀ i, Continuous (C i)) →
        (∀ i d u, C i (topEdge d,u) = C i (bottom d,u)) →
        (∀ i x, C i x ∈ Icc (3/4 : ℝ) (5/4)) →
      ∀ level : Bool → ℝ, (∀ i, level i ∈ Icc lo H) →
      ∃ (x : FrameBase τ) (a b : Time) (r s : ℝ),
        (∀ i, growth K hw hw' x i * C i x = level i) ∧
        (∀ i, gap w x i ∈ Ioo w (1-w)) ∧
        Realized K hw hw' σ c p μ κ E x a b r s := by
  obtain ⟨τ₀,τ,σ,η,hρ,_,ht,ht',hs,hη,select⟩ := twoRays K exterior
  obtain ⟨c,hc,uniform⟩ := uniform_separated_split K ht hρ hs
  obtain ⟨ε,he,near⟩ := uniform (η/2) (half_pos hη)
  obtain ⟨p,μ,κ,ζ,hp,hm,hk,hζ,certificate⟩ := small_model K ht hρ hc he
  let H := min (1/2 : ℝ) (ε/2)
  have pos : 0 < H := lt_min (by norm_num) (half_pos he)
  have small : H < 3/4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ,σ,c,p,μ,κ,min ε ζ,H,ht,ht',hs,hc,hp.1,hm.1,hk,lt_min he hζ,pos,?_⟩
  intro lo hlo _
  obtain ⟨w,hw,hw',choose⟩ := select lo H hlo small
  refine ⟨w,hw,hw',?_⟩
  intro E ce se be C cc sc bc level rangeL
  obtain ⟨x,a,b,r,s,levels,inside,gaps,apart,hr,hs',red,blue,pr,ps⟩ :=
    choose (pair K hw hw' c (η/2) p μ κ E) (pair_cont K hw hw' p μ κ E ht hc (η/2) ce)
      (pair_periodic K hw hw' p μ κ E c (η/2) se)
      (fun i y t _ => pair_close K hw hw' p μ κ E c hη i y t)
      C cc sc bc level rangeL
  have bounds (i : Bool) : |growth K hw hw' x i| < ε :=
    small_increase (levels i) (bc i x) (hlo.trans_le (rangeL i).1)
      ((rangeL i).2.trans (min_le_right _ _))
  have ne := lt_min_iff.mp (be false x r hr)
  have nf := lt_min_iff.mp (be true x s hs')
  let h := offset hw hw' x false
  let j := offset hw hw' x true
  obtain ⟨ha,jb,cr,cb,red',blue',sep⟩ :=
    near x.1 a b h j (wz K hw hw' x) κ r s p μ (E false x r) (E true x s)
      (anchor_wz K hw hw' x) gaps apart hr hs' pr ps (bounds false) (bounds true)
      (by rw [abs_of_pos hp.1]; exact hp.2) (by rw [abs_of_pos hm.1]; exact hm.2)
      ne.1 nf.1 red blue
  refine ⟨x,a,b,r,s,levels,inside,gaps,apart,hr,hs',cr,cb,?_⟩
  exact fit_of_samples (h := h) (j := j) (κ := κ) hs gaps
    (offset_pos hw hw' x false) (offset_pos hw hw' x true) ha jb sep red' blue'
    (certificate x.1 h r s hr hs' pr ps _ _ ne.2 nf.2)

end
end Tame.Ray.Split
