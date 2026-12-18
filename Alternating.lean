module

public import Tame.OrderedFamily
public import Tame.LineList

@[expose] public section

/-!
# Forward hit order for a split configuration

Both counted stations are at least ρ. Restricting the two perturbations to
half this distance keeps both actual hits strictly beyond the second frame
basepoint after projection to the original secant. In the collinear case
these projections are the actual points themselves.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
open scoped RealInnerProductSpace
noncomputable section

variable {τ w : ℝ}

def AheadHits (K : Knot) (x : FrameBase τ) (a b : Time) : Prop :=
  0 < ⟪travel K (x.1,a) - second K x.1, second K x.1 - first K x.1⟫ ∧
  0 < ⟪travel K (x.1,b) - second K x.1, second K x.1 - first K x.1⟫

theorem ahead_of_counted (K : Knot) (ht : 0 < τ) {z : Base τ} {r η ρ : ℝ} {P : Space}
    (small : η < ρ) (hr : 0 ≤ r) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r)
    (near : dist P (secant K z r) ≤ η) :
    0 < ⟪P - second K z,second K z - first K z⟫ := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr g
  have bound := real_inner_le_norm (secant K z r - P) (direction K z)
  rw [direction_norm K ht z,mul_one,← dist_eq_norm,dist_comm] at bound
  have e : secant K z r - P = r • direction K z - (P - second K z) := by
    unfold secant
    abel
  rw [e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    direction_norm K ht z,one_pow,mul_one] at bound
  rw [scalar_direction K ht z,real_inner_smul_right]
  exact mul_pos (norm_pos_iff.mpr (secant_nonzero K ht z))
    (by linarith only [low,near,small,bound])

set_option maxHeartbeats 1200000 in
theorem ordered_family_forward (K : Knot) (exterior : SignedTests K) :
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
        Realized K hw hw' σ c p μ κ E x a b r s ∧ AheadHits K x a b := by
  obtain ⟨ρ,τ,σ,η₀,hρ,_,ht,ht',hs,hη₀,select⟩ := twoRays K exterior
  let η := min η₀ (ρ/2)
  have hη : 0 < η := lt_min hη₀ (half_pos hρ)
  have smallη : η < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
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
      (fun i y t _ => (pair_close K hw hw' p μ κ E c hη i y t).trans (min_le_left _ _))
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
  have redNear := pair_close K hw hw' p μ κ E c hη false x r
  have blueNear := pair_close K hw hw' p μ κ E c hη true x s
  rw [red] at redNear
  rw [blue] at blueNear
  have forwardPair : AheadHits K x a b :=
    ⟨ahead_of_counted K ht smallη hr.1 pr redNear,
      ahead_of_counted K ht smallη hs'.1 ps blueNear⟩
  refine ⟨x,a,b,r,s,levels,inside,⟨gaps,apart,hr,hs',cr,cb,?_⟩,forwardPair⟩
  exact fit_of_samples (h := h) (j := j) (κ := κ) hs gaps
    (offset_pos hw hw' x false) (offset_pos hw hw' x true) ha jb sep red' blue'
    (certificate x.1 h r s hr hs' pr ps _ _ ne.2 nf.2)

end
end Tame.Ray.Split
