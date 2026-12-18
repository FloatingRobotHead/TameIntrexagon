module

public import Tame.SplitLimit
public import Tame.FrameMap

@[expose] public section

/-!
# Safe changed rays at unequal starting points

The weight k of U is 1−κ for red and κ for blue. We clip the
denominator outside the valid region and cut off the actual error at
each station. This gives a globally continuous ray for arbitrary frames,
even for a starting point at W. The cutoffs are identically one at
sufficiently small levels on counted records.
-/

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
open scoped RealInnerProductSpace
noncomputable section

def vector (A U W : Space) (k : ℝ) := W - ((1-k) • A + k • U)
def ahead (A U W u : Space) (k : ℝ) := ⟪vector A U W k,u⟫
def station (δ : ℝ) (A U W : Space) (k r : ℝ) := 1 + r / max δ ‖vector A U W k‖
def model (k m μ s : ℝ) : Point := (s, m * ξ μ s, (2*k-1)*(s-1))

theorem model_red (κ μ s : ℝ) : model (1-κ) 1 μ s = V μ κ s := by
  simp only [model,V,one_mul,show 2*(1-κ)-1 = 1-2*κ by ring]

theorem model_blue (κ μ s : ℝ) : model κ (-1) μ s = D μ κ s := by
  simp only [model,D,neg_one_mul,show 2*κ-1 = -(1-2*κ) by ring]

def sample (δ : ℝ) (A U W Z : Space) (k m r p μ : ℝ) (e : Point) :=
  frameMap A U W Z p (toSpace (model k m μ (station δ A U W k r) + e))

theorem sample_zero (δ : ℝ) (A U W Z : Space) (k m r : ℝ) :
    sample δ A U W Z k m r 0 0 0 =
    W + (r / max δ ‖vector A U W k‖) • vector A U W k := by
  unfold sample
  rw [add_zero,frameMap_apply]
  simp only [model,ξ,station,zero_mul,zero_div,sub_zero,mul_zero,add_sub_cancel_left]
  unfold vector
  module

theorem vector_multiple {A U W : Space} {c : ℝ} (eq : W-U = c • (W-A)) (k : ℝ) :
    vector A U W k = (1-k+k*c) • (W-A) := by
  rw [add_smul,mul_smul,← eq]
  unfold vector
  module

theorem scalar_direction (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    second K z - first K z = ‖second K z - first K z‖ • direction K z := by
  rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

theorem direction_norm (K : Knot) {τ : ℝ} (ht : 0 < τ) (z : Base τ) :
    ‖direction K z‖ = 1 := by
  rw [direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (secant_nonzero K ht z))]

/-- No orientation assumption is needed to get this identity. -/
theorem parallel {K : Knot} {τ : ℝ} (ht : 0 < τ) (z : Base τ) {h : Time}
    {l : LineParam} (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) (k : ℝ) :
    let A := first K z
    let U := travel K (z,h)
    let W := second K z
    vector A U W k = ahead A U W (direction K z) k • direction K z := by
  obtain ⟨c,hc⟩ := scalar_of_zero K ht z onW zero
  dsimp only
  unfold ahead
  rw [vector_multiple hc,scalar_direction K ht z,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,direction_norm K ht z,one_pow,mul_one,mul_smul]

theorem forward {K : Knot} {τ : ℝ} {z : Base τ} {a b h : Time} {r s : ℝ}
    (q : Straight K z a b r s) {l : LineParam} (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) (k : Time) :
    0 < ahead (first K z) (travel K (z,h)) (second K z) (direction K z) k := by
  obtain ⟨c,cp,hc⟩ := q.positive_scalar onW zero
  have kv : 0 < 1-k.val + k.val*c := by
    rcases k.property.1.eq_or_lt with e|p
    · rw [← e]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr k.property.2) (mul_pos p cp)
  unfold ahead
  rw [vector_multiple hc,scalar_direction K q.positive z,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,direction_norm K q.positive z,one_pow,mul_one]
  exact mul_pos kv (norm_pos_iff.mpr (secant_nonzero K q.positive z))

/-- A continuous switch, off below 0 and fully on above 1. -/
def switch (x : ℝ) := max 0 (min 1 x)

def weight (δ σ a : ℝ) (v : Space) :=
  switch (a/δ - 1) * switch (2 - ‖v‖/σ)

theorem small {δ σ a : ℝ} (hs : 0 < σ) (v : Space) :
    ‖weight δ σ a v • v‖ ≤ 2*σ := by
  have nn (x : ℝ) : 0 ≤ switch x := le_max_left _ _
  have ub (x : ℝ) : switch x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have bound : weight δ σ a v ≤ 1 := mul_le_one₀ (ub _) (nn _) (ub _)
  rw [norm_smul_of_nonneg (show 0 ≤ weight δ σ a v from mul_nonneg (nn _) (nn _))]
  rcases le_total ‖v‖ (2*σ) with h|h
  · exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans h
  have hz : switch (2 - ‖v‖/σ) = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr ((le_div_iff₀ hs).mpr h)))
  rw [weight,hz,mul_zero,zero_mul]; positivity

theorem full {δ σ a : ℝ} (hd : 0 < δ) (hs : 0 < σ) {v : Space}
    (ha : 2*δ ≤ a) (hv : ‖v‖ ≤ σ) : weight δ σ a v = 1 := by
  have on (x : ℝ) (h : 1 ≤ x) : switch x = 1 := by
    rw [switch,min_eq_left h,max_eq_right zero_le_one]
  rw [weight,on _ (by linarith [(le_div_iff₀ hd).mpr ha]),
    on _ (by linarith [(div_le_one hs).mpr hv]),one_mul]

def change (δ σ : ℝ) (A U W Z u : Space) (k m r p μ : ℝ) (e : Point) :=
  let v := sample δ A U W Z k m r p μ e - (W + r • u)
  W + r • u + weight δ σ (ahead A U W u k) v • v

theorem close {δ σ : ℝ} (hs : 0 < σ) (A U W Z u : Space) (k m r p μ : ℝ) (e : Point) :
    dist (change δ σ A U W Z u k m r p μ e) (W + r • u) ≤ 2*σ := by
  rw [dist_eq_norm,change,add_sub_cancel_left]
  exact small hs _

theorem exact_change {δ σ : ℝ} (hd : 0 < δ) (hs : 0 < σ) {A U W Z u : Space}
    {k m r p μ : ℝ} {e : Point} (ha : 2*δ ≤ ahead A U W u k)
    (hv : dist (sample δ A U W Z k m r p μ e) (W + r • u) ≤ σ) :
    change δ σ A U W Z u k m r p μ e = sample δ A U W Z k m r p μ e := by
  rw [dist_eq_norm] at hv
  rw [change,full hd hs ha hv,one_smul,add_sub_cancel]

theorem parallel_sample {δ : ℝ} {A U W Z u : Space} {k : ℝ} (m r : ℝ)
    (unit : ‖u‖ = 1) (par : vector A U W k = ahead A U W u k • u)
    (hd : 0 < δ) (ha : δ ≤ ahead A U W u k) :
    sample δ A U W Z k m r 0 0 0 = W + r • u := by
  have hp := hd.trans_le ha
  rw [sample_zero,par,norm_smul_of_nonneg hp.le,unit,mul_one,max_eq_right ha,
    smul_smul,div_mul_cancel₀ _ hp.ne']

/-- On the zero level the clipped ray is always the original one.
Even a collinear starting point beyond W causes no problem. -/
theorem change_zero {δ : ℝ} (hd : 0 < δ) (σ m r : ℝ) {A U W Z u : Space}
    {k : ℝ} (unit : ‖u‖ = 1) (par : vector A U W k = ahead A U W u k • u) :
    change δ σ A U W Z u k m r 0 0 0 = W + r • u := by
  rcases le_total δ (ahead A U W u k) with h|h
  · simp [change,parallel_sample m r unit par hd h]
  have off : switch (ahead A U W u k / δ - 1) = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr ((div_le_one hd).mpr h)))
  simp only [change,weight,off,zero_mul,zero_smul,add_zero]

end
end Tame.Ray.Split
