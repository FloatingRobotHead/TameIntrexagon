module

public import ProjectionCells
public import GraphUniform

@[expose] public section

/-!
# Separating the unchanged cells of a knot from one graph move

A nearby cell has its entire arc and its entire chord on the same side
of the open height interval for the move. A distant cell misses the
support ball. No differentiability or modulus of graph slope is required.
-/
namespace Tame.MeshArc
open Set Filter
noncomputable section
variable {K : Knot} {n : ℕ}

structure Fine (K : Knot) (n : ℕ) (δ ε : ℝ) : Prop where
  pos : 0 < ε
  short : 1 / (n+3:ℝ) < δ
  charts : ∀ i : Fin (n+3), ∃ L : Space →L[ℝ] ℝ,
    StrictMonoOn (L ∘ K.curve) (Icc (first i - 2*δ) (first i + 2*δ))
  small : ∀ i : Fin (n+3), ∀ x ∈ Icc (first i) (last i), ∀ y ∈ Icc (first i) (last i),
    dist (K.curve x) (K.curve y) ≤ ε
  near : ∀ i j : Fin (n+3), dist (K.curve (first i)) (K.curve (first j)) < 4*ε →
    ∃ k : ℤ, |first j + k - first i| < δ

theorem eventually_fine (h : LocallyProjected K) :
    ∃ δ ε : ℝ, ∀ᶠ n : ℕ in atTop, Fine K n δ ε := by
  obtain ⟨r,hr,charts⟩ := h.uniform
  obtain ⟨b,hb,near⟩ := knot_uniform_sep K (half_pos hr)
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (K.continuous.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨d,hd,bd⟩ := Metric.uniformContinuousOn_iff.mp uc (b/4) (by positivity)
  let s := min (r/2) d
  have hs : 0 < s := lt_min (half_pos hr) hd
  obtain ⟨m,hm⟩ := exists_nat_gt (1/s)
  refine ⟨r/2,b/4,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have step : 1 / (n+3:ℝ) < s := by
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ hs]
    have ml : (m:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨by positivity,step.trans_le (min_le_left _ _),?_,?_,?_⟩
  · intro i
    rw [show 2*(r/2) = r by ring]
    exact charts _ (start_mem i)
  · intro i x hx y hy
    have incl : Icc (first i) (last i) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (left i) (right i)
    apply le_of_lt
    apply bd x (incl hx) y (incl hy)
    have less := step.trans_le (min_le_right _ _)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,width i,less]
  · intro i j l
    exact near _ (start_mem i) _ (start_mem j) (by linarith)

variable {δ ε : ℝ} {i j : Fin (n+3)} (f : Fine K n δ ε)
include f

theorem local_interval :
    Icc (first i) (last i) ⊆ Icc (first i - 2*δ) (first i + 2*δ) := by
  have pos : 0 < δ := lt_trans (by positivity) f.short
  exact Icc_subset_Icc (by linarith) (by linarith [width i,f.short])

theorem close_cell {x : Space} (hx : x ∈ arc K j ∪ chord K j) :
    dist x (K.curve (first j)) ≤ ε := by
  have sm := f.small j _ (left_mem_Icc.mpr (lt j).le)
  rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · rw [dist_comm]
    exact sm t (Ico_subset_Icc_self ht)
  have q := sm _ (right_mem_Icc.mpr (lt j).le)
  have e : edge (K.curve (first j)) (K.curve (last j)) t - K.curve (first j) =
      t • (K.curve (last j) - K.curve (first j)) := by unfold edge; module
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,← dist_eq_norm,dist_comm]
  exact (mul_le_of_le_one_left dist_nonneg ht.2.le).trans q

theorem shield (ne : j ≠ i) {L : Space →L[ℝ] ℝ}
    (chart : StrictMonoOn (L ∘ K.curve) (Icc (first i - 2*δ) (first i + 2*δ)))
    {x : Space} (hx : x ∈ arc K j ∪ chord K j) :
    3*ε ≤ dist x (K.curve (first i)) ∨
    L x ∉ Ioo (L (K.curve (first i))) (L (K.curve (last i))) := by
  apply or_iff_not_imp_left.mpr
  intro close
  have near : dist (K.curve (first i)) (K.curve (first j)) < 4*ε := by
    refine (dist_triangle _ x _).trans_lt ?_
    rw [dist_comm _ x]
    linarith [close_cell f hx]
  obtain ⟨k,hk⟩ := f.near i j near
  obtain ⟨low,high⟩ := abs_lt.mp hk
  have sub (t) (ht : t ∈ Icc (first j) (last j)) :
      t+k ∈ Icc (first i - 2*δ) (first i + 2*δ) := by
    have pos : 0 < δ := lt_trans (by positivity) f.short
    constructor <;> linarith only [ht.1,ht.2,low,high,pos,width j,f.short]
  have per (t : ℝ) : (L ∘ K.curve) (t + k) = L (K.curve t) := by
    simp only [Function.comp_apply]
    rw [show K.curve (t+k) = K.curve t by simpa only [mul_one] using K.periodic.int_mul k t]
  have ai := local_interval (i := i) f (left_mem_Icc.mpr (lt i).le)
  have bi := local_interval (i := i) f (right_mem_Icc.mpr (lt i).le)
  have sides : (∀ t ∈ Icc (first j) (last j), L (K.curve t) ≤ L (K.curve (first i))) ∨
      (∀ t ∈ Icc (first j) (last j), L (K.curve (last i)) ≤ L (K.curve t)) := by
    rcases separate ne k with early|late
    · left
      intro t ht
      rw [← per t]
      exact chart.monotoneOn (sub t ht) ai (by linarith [ht.2])
    right
    intro t ht
    rw [← per t]
    exact chart.monotoneOn bi (sub t ht) (by linarith [ht.1])
  intro hit
  rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · rcases sides with b|b
    · exact hit.1.not_ge (b _ (Ico_subset_Icc_self ht))
    exact hit.2.not_ge (b _ (Ico_subset_Icc_self ht))
  simp only [edge,map_add,map_smul,smul_eq_mul,mem_Ioo] at hit
  have convex (c : ℝ) : (1-t)*c + t*c = c := by ring
  rcases sides with b|b
  · apply hit.1.not_ge
    exact (add_le_add (mul_le_mul_of_nonneg_left (b _ (left_mem_Icc.mpr (lt j).le))
      (sub_nonneg.mpr ht.2.le)) (mul_le_mul_of_nonneg_left
        (b _ (right_mem_Icc.mpr (lt j).le)) ht.1)).trans_eq (convex _)
  apply hit.2.not_ge
  exact (convex _).symm.trans_le (add_le_add (mul_le_mul_of_nonneg_left
    (b _ (left_mem_Icc.mpr (lt j).le)) (sub_nonneg.mpr ht.2.le)) (mul_le_mul_of_nonneg_left
      (b _ (right_mem_Icc.mpr (lt j).le)) ht.1))

end
end Tame.MeshArc
