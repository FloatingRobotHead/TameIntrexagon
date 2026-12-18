module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Shrinking a compact convex set along rays from a marked point

Distance to the set is nondecreasing on rays from the marked point.
Thus a positive radial factor increasing with this distance gives a
strictly increasing change of radius, even when the marked point lies
on the boundary. The factor reaches one outside a prescribed collar.
-/
namespace Tame
open Set Function Metric Filter Topology
noncomputable section
local notation "P" => (ℝ × ℝ)

private theorem convex_radial_distance {L : Set P} (cv : Convex ℝ L)
    {p : P} (hp : p ∈ L) (x : P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    infDist (p + t • (x-p)) L ≤ infDist x L := by
  apply (le_infDist ⟨p,hp⟩).mpr
  intro y hy
  have mem : p + t • (y-p) ∈ L :=
    cv.segment_subset hp hy (by rw [segment_eq_image']; exact ⟨t,ht,rfl⟩)
  apply (infDist_le_dist_of_mem mem).trans
  rw [dist_add_left,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg ht.1,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem radial_bijective (p : P) (a : P → ℝ) (ca : Continuous a)
    {ρ : ℝ} (pos : 0 < ρ) (low : ∀ x, ρ ≤ a x)
    (mono : ∀ x, ∀ t ∈ Icc (0:ℝ) 1, a (p + t • (x-p)) ≤ a x) :
    Bijective (fun x => p + a x • (x-p)) := by
  have inj (x y : P) (e : p + a x • (x-p) = p + a y • (y-p)) (le : a x ≤ a y) :
      x = y := by
    have py := pos.trans_le (low y)
    have h : p + (a x/a y) • (x-p) = y := by
      rw [div_eq_inv_mul,mul_smul,add_left_cancel e,inv_smul_smul₀ py.ne',add_sub_cancel]
    have k := mono x (a x/a y)
      ⟨div_nonneg (pos.trans_le (low x)).le py.le,(div_le_one py).mpr le⟩
    rw [h] at k
    rw [le_antisymm le k,div_self py.ne',one_smul,add_sub_cancel] at h
    exact h
  constructor
  · intro x y e
    exact (le_total (a x) (a y)).elim (inj _ _ e) (fun le => (inj y x e.symm le).symm)
  intro y
  let u (t : ℝ) := p + t • (y-p)
  have c : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have h : 1 ≤ a (u ρ⁻¹) * ρ⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ pos,one_mul]
    exact low _
  obtain ⟨t,eq⟩ := intermediate_value_univ 0 ρ⁻¹ ((ca.comp c).mul continuous_id)
    (show (1:ℝ) ∈ Icc (a (u 0)*0) (a (u ρ⁻¹)*ρ⁻¹) from ⟨by simp,h⟩)
  change a (u t) * t = 1 at eq
  refine ⟨u t,?_⟩
  change p + a (u t) • (u t-p) = y
  rw [show u t-p = t • (y-p) from add_sub_cancel_left _ _,smul_smul,eq,one_smul,add_sub_cancel]

private theorem closed_supported {U K : Set P} (op : IsOpen U) (cp : IsCompact K)
    (sub : U ⊆ K) {F : P → P} (cf : Continuous F) (fix : ∀ x ∉ U, F x = x) :
    IsClosedMap F := by
  intro A cl
  have eq : F '' A = F '' (K ∩ A) ∪ (Uᶜ ∩ A) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases h : x ∈ U
      · exact Or.inl ⟨x,⟨sub h,hx⟩,rfl⟩
      rw [fix x h]
      exact Or.inr ⟨h,hx⟩
    rintro _ (⟨x,hx,rfl⟩|⟨hx,ha⟩)
    · exact ⟨x,hx.2,rfl⟩
    exact ⟨_,ha,fix _ hx⟩
  rw [eq]
  exact ((cp.inter_right cl).image cf).isClosed.union (op.isClosed_compl.inter cl)

theorem plane_contract_local {L W V : Set P} (cp : IsCompact L) (cv : Convex ℝ L)
    {p : P} (hp : p ∈ L) (ow : IsOpen W) (sw : L ⊆ W) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : P ≃ₜ P, EqOn G id Wᶜ ∧ MapsTo G L V ∧ (∀ x, G x ∈ segment ℝ p x) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ x in 𝓝 p, G x = p + t • (x-p) := by
  obtain ⟨δ,hd,sub⟩ := cp.exists_cthickening_subset_open ow sw
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp ov p pv
  obtain ⟨B,hB⟩ := cp.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := p))).continuousOn
  have bn : 0 ≤ B := (norm_nonneg _).trans (hB p hp)
  let ρ := min 1 (ε / (B+1))
  have pos : 0 < ρ := lt_min one_pos (div_pos he (by linarith))
  have small : ρ * B < ε := by
    have h : ρ * (B+1) ≤ ε := (le_div_iff₀ (by linarith : 0 < B+1)).mp (min_le_right _ _)
    linarith
  let a (x : P) := min 1 (max ρ (infDist x L / δ))
  have ca : Continuous a := continuous_const.min
    (continuous_const.max ((continuous_infDist_pt L).div_const _))
  have low (x) : ρ ≤ a x := le_min (min_le_left _ _) (le_max_left _ _)
  have mono (x) (t) (ht : t ∈ Icc (0:ℝ) 1) : a (p + t • (x-p)) ≤ a x :=
    min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (convex_radial_distance cv hp x ht) hd.le))
  let F (x : P) := p + a x • (x-p)
  have cf : Continuous F := continuous_const.add (ca.smul (continuous_id.sub continuous_const))
  have fixed (x : P) (h : x ∉ thickening δ L) : F x = x := by
    have far : δ ≤ infDist x L :=
      le_of_not_gt (fun e => h ((mem_thickening_iff_infDist_lt ⟨p,hp⟩).mpr e))
    have e : a x = 1 := min_eq_left ((one_le_div hd).mpr far |>.trans (le_max_right _ _))
    unfold F
    rw [e,one_smul,add_sub_cancel]
  have closed := closed_supported isOpen_thickening cp.cthickening
    (thickening_subset_cthickening δ L) cf fixed
  let G := (Equiv.ofBijective F (radial_bijective p a ca pos low mono)).toHomeomorphOfContinuousClosed
    cf closed
  refine ⟨G,fun x hx => fixed x (fun h => hx (sub (thickening_subset_cthickening δ L h))),?_,?_,?_⟩
  · intro x hx
    apply ball
    change dist (p + a x • (x-p)) p < ε
    have eq : a x = ρ := by
      unfold a
      rw [infDist_zero_of_mem hx,zero_div,max_eq_left pos.le,min_eq_right (min_le_left _ _)]
    rw [eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pos.le]
    exact (mul_le_mul_of_nonneg_left (hB x hx) pos.le).trans_lt small
  · intro x
    rw [segment_eq_image']
    exact ⟨a x,⟨pos.le.trans (low x),min_le_left _ _⟩,rfl⟩
  refine ⟨ρ,pos,?_⟩
  have d : infDist p L / δ < ρ := by rw [infDist_zero_of_mem hp,zero_div]; exact pos
  filter_upwards [(((continuous_infDist_pt L).div_const δ).tendsto p).eventually_lt_const d]
    with x hx
  have e : a x = ρ := by
    unfold a
    rw [max_eq_left hx.le,min_eq_right (min_le_left _ _)]
  change p + a x • (x-p) = _
  rw [e]

theorem plane_contract {L W V : Set P} (cp : IsCompact L) (cv : Convex ℝ L)
    {p : P} (hp : p ∈ L) (ow : IsOpen W) (sw : L ⊆ W) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : P ≃ₜ P, EqOn G id Wᶜ ∧ MapsTo G L V ∧ ∀ x, G x ∈ segment ℝ p x := by
  obtain ⟨G,h,m,s,_⟩ := plane_contract_local cp cv hp ow sw ov pv
  exact ⟨G,h,m,s⟩

end
end Tame
