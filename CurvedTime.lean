module

public import Tame.Obstruction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Every open time interval contains a regular point at which velocity
and acceleration are linearly independent. No positive lower bound on
speed is required. -/
namespace Tame
open Set Topology

private theorem constant_derivative_zero {f : ℝ → Space} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : f s = f t := by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo _ _ hs ht
  · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · exact fun x hx => (hd x hx).deriv

private theorem normalized_derivative_zero {v : ℝ → Space} {x : ℝ}
    (p : Space →L[ℝ] ℝ) (nz : p (v x) ≠ 0) (hv : DifferentiableAt ℝ v x)
    (lin : deriv v x ∈ Submodule.span ℝ {v x}) :
    HasDerivAt (fun t => (p (v t))⁻¹ • v t) 0 x := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp lin
  have d : HasDerivAt v (r • v x) x := hr.symm ▸ hv.hasDerivAt
  have e := p.hasFDerivAt.comp_hasDerivAt x d
  have h := (e.inv nz).smul d
  have zero : (p (v x))⁻¹ • (r • v x) + (-p (r • v x) / p (v x) ^ 2) • v x = 0 := by
    rw [map_smul,smul_eq_mul,smul_smul,← add_smul]
    have k : (p (v x))⁻¹ * r + -(r * p (v x)) / p (v x) ^ 2 = 0 := by
      field_simp
      ring
    rw [k,zero_smul]
  exact zero ▸ (show HasDerivAt (fun t => (p (v t))⁻¹ • v t)
    ((p (v x))⁻¹ • (r • v x) + (-p (r • v x) / p (v x) ^ 2) • v x) x from h)

theorem exists_curved_local {K : Knot} (h : ContDiff ℝ 2 K.curve)
    {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty)
    (thin : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ P n : Space, ¬ MapsTo K.curve W (Ray.axisLine P n)) :
    ∃ u ∈ U, deriv K.curve u ≠ 0 ∧ deriv (deriv K.curve) u ∉ Submodule.span ℝ {deriv K.curve u} := by
  have c : ContDiff ℝ 1 (deriv K.curve) := (contDiff_succ_iff_deriv (n := 1)).mp h |>.2.2
  have d : Differentiable ℝ K.curve := (contDiff_succ_iff_deriv (n := 1)).mp h |>.1
  have dv : Differentiable ℝ (deriv K.curve) := c.differentiable one_ne_zero
  obtain ⟨t,ht,hv⟩ : ∃ t ∈ U, deriv K.curve t ≠ 0 := by
    by_contra! all
    obtain ⟨t,ht⟩ := ne
    obtain ⟨a,b,ht,ab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds ht)
    obtain ⟨s,ts,bd⟩ := exists_between (lt_min ht.2 (lt_add_of_pos_right t zero_lt_one))
    obtain ⟨sb,st⟩ := lt_min_iff.mp bd
    apply Ray.knot_distinct K ts st
    refine constant_derivative_zero ?_ ht ⟨ht.1.trans ts,sb⟩
    intro x hx
    exact (all x (ab hx)) ▸ (d x).hasDerivAt
  let p : Space →L[ℝ] ℝ := innerSL ℝ (deriv K.curve t)
  have nz : p (deriv K.curve t) ≠ 0 := inner_self_ne_zero.mpr hv
  have openV : IsOpen {x | p (deriv K.curve x) ≠ 0} :=
    (isClosed_eq (p.continuous.comp c.continuous) continuous_const).isOpen_compl
  obtain ⟨a,b,ht',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((op.inter openV).mem_nhds (show t ∈ _ from ⟨ht,nz⟩))
  by_contra! bad
  let f (x : ℝ) := (p (deriv K.curve x))⁻¹ • deriv K.curve x
  have df (x) (hx : x ∈ Ioo a b) : HasDerivAt f 0 x := by
    have nonzero : p (deriv K.curve x) ≠ 0 := (sub hx).2
    apply normalized_derivative_zero p nonzero (dv x)
    apply bad _ (sub hx).1
    exact fun e => nonzero (by rw [e,map_zero])
  have vel (x) (hx : x ∈ Ioo a b) : deriv K.curve x = p (deriv K.curve x) • f t := by
    rw [← constant_derivative_zero df hx ht']
    exact (smul_inv_smul₀ (show p (deriv K.curve x) ≠ 0 from (sub hx).2) _).symm
  let g (x : ℝ) := K.curve x - p (K.curve x) • f t
  have dg (x) (hx : x ∈ Ioo a b) : HasDerivAt g 0 x := by
    have hk := (d x).hasDerivAt
    have hg := hk.sub ((p.hasFDerivAt.comp_hasDerivAt x hk).smul_const (f t))
    rw [sub_eq_zero.mpr (vel x hx)] at hg
    exact hg
  apply thin (Ioo a b) (fun _ hx => (sub hx).1) isOpen_Ioo ⟨t,ht'⟩ (g t) (f t)
  intro x hx
  change K.curve x - g t ∈ Submodule.span ℝ {f t}
  rw [← constant_derivative_zero dg hx ht']
  exact Submodule.mem_span_singleton.mpr ⟨p (K.curve x), (sub_sub_cancel _ _).symm⟩

theorem exists_curved {K : Knot} (h : ContDiff ℝ 2 K.curve) (thin : NoPlanarArc K)
    {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ u ∈ U, deriv K.curve u ≠ 0 ∧ deriv (deriv K.curve) u ∉ Submodule.span ℝ {deriv K.curve u} := by
  apply exists_curved_local h op ne
  intro W _ o non P n maps
  have proper : Submodule.span ℝ {n} ≠ ⊤ := by
    by_cases hn : n = 0
    · rw [hn,Submodule.span_zero_singleton]
      exact bot_ne_top
    intro full
    have dim := finrank_span_singleton (K := ℝ) hn
    rw [full] at dim
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨t,ht⟩ := non
  have e := interior_maximal (show W ⊆ K.curve ⁻¹' Ray.axisLine P n from maps) o ht
  rw [Ray.axisLine,thin _ _ proper] at e
  exact e

end Tame
