module

public import CylinderLocal
public import CylinderPolarDef
public import LocalReal

@[expose] public section

/-! A square polar coordinate change is locally the product of two
one-dimensional changes followed by a triangular map, away from corners. -/
namespace Tame.Cylinder
open Set Filter Topology
noncomputable section
local notation "P" => (ℝ × ℝ)

def stage (w : ℝ → P) (p : Total) : Total := (Real.exp p.1.2 • w p.1.1,p.2)

def swapFirst : Total ≃L[ℝ] Total :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private theorem stage_first {w : ℝ → P} (cw : Continuous w)
    (iw : IsLocallyInjective w) (x : Total) {a : ℝ} (na : a ≠ 0)
    (eq : ∀ᶠ u in 𝓝 x.1.1, (w u).1 = a) : GoodAt x (stage w) := by
  have inj : ∃ U ∈ 𝓝 x.1.1, InjOn (fun u => (w u).2) U := by
    obtain ⟨V,op,hx,hV⟩ := iw x.1.1
    refine ⟨V ∩ {u | (w u).1 = a},inter_mem (op.mem_nhds hx) eq,?_⟩
    intro u hu v hv e
    exact hV hu.1 hv.1 (Prod.ext (hu.2.trans hv.2.symm) e)
  obtain ⟨F,hF,tF⟩ := extend_local_real _ cw.snd x.1.1 inj
  obtain ⟨G,hG,tG⟩ := extend_local_real Real.exp Real.continuous_exp x.1.2
    ⟨univ,univ_mem,Real.exp_injective.injOn⟩
  let f (p : Total) : Total := (((w p.1.1).2,Real.exp p.1.2),p.2)
  have gf : GoodAt x f := by
    refine (GoodAt.pair x tF tG).congr ?_
    filter_upwards [hF.comp_tendsto (continuous_fst.fst.tendsto x),
      hG.comp_tendsto (continuous_fst.snd.tendsto x)] with p hp gp
    exact Prod.ext (Prod.ext hp gp) rfl
  let L := ((GoodAt.scaleAxis a na).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)
  have gs := (GoodAt.linear (f x) swapFirst).comp gf
  have gr := (GoodAt.radial (swapFirst (f x)) (Real.exp_pos _)).comp (f := swapFirst ∘ f) gs
  refine ((GoodAt.linear _ L).comp gr).congr ?_
  filter_upwards [(continuous_fst.fst.tendsto x).eventually eq] with p hp
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change a * Real.exp p.1.2 = Real.exp p.1.2 * (w p.1.1).1
  rw [hp,mul_comm]

def Side (w : ℝ → P) (t : ℝ) :=
  (∃ a : ℝ, a ≠ 0 ∧ ∀ᶠ u in 𝓝 t, (w u).1 = a) ∨
  (∃ a : ℝ, a ≠ 0 ∧ ∀ᶠ u in 𝓝 t, (w u).2 = a)

theorem stage_good {w : ℝ → P} (cw : Continuous w) (iw : IsLocallyInjective w)
    (x : Total) (h : Side w x.1.1) : GoodAt x (stage w) := by
  rcases h with ⟨a,na,eq⟩ | ⟨a,na,eq⟩
  · exact stage_first cw iw x na eq
  let v (t : ℝ) := ((w t).2,(w t).1)
  have iv : IsLocallyInjective v := by
    intro t
    obtain ⟨U,o,h,i⟩ := iw t
    refine ⟨U,o,h,fun _ hx _ hy e => i hx hy ?_⟩
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have g := stage_first (w := v) (cw.snd.prodMk cw.fst) iv x na eq
  exact (GoodAt.linear _ swapFirst).comp g

private theorem side_of_abs {f : ℝ → ℝ} (cf : Continuous f) (x : ℝ)
    (h : ∀ᶠ t in 𝓝 x, |f t| = 1) : ∃ a : ℝ, a ≠ 0 ∧ ∀ᶠ u in 𝓝 x, f u = a := by
  rcases lt_or_ge (f x) 0 with neg | pos
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    filter_upwards [h,(cf.tendsto x).eventually_lt_const neg] with u hu he
    rw [abs_of_neg he] at hu
    exact (neg_neg _).symm.trans (congrArg Neg.neg hu)
  have hp : 0 < f x := by rw [← abs_of_nonneg pos,h.self_of_nhds]; exact zero_lt_one
  refine ⟨1,one_ne_zero,?_⟩
  filter_upwards [h,(cf.tendsto x).eventually_const_lt hp] with u hu he
  rwa [abs_of_pos he] at hu

theorem side_near {w : ℝ → P} (cw : Continuous w) (nw : ∀ t, ‖w t‖ = 1)
    {x : ℝ} {Q : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, Q y) : ∃ y, Q y ∧ Side w y := by
  by_cases g : ∀ᶠ t in 𝓝 x, |(w t).1| = 1
  · exact ⟨x,h.self_of_nhds,Or.inl (side_of_abs cw.fst x g)⟩
  have mn (t) : max |(w t).1| |(w t).2| = 1 := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using nw t
  obtain ⟨t,ht,ne⟩ := (h.and_frequently (not_eventually.mp g)).exists
  have lt : |(w t).1| < 1 := lt_of_le_of_ne ((le_max_left _ _).trans_eq (mn t)) ne
  refine ⟨t,ht,Or.inr (side_of_abs cw.snd t ?_)⟩
  filter_upwards [(cw.fst.abs.tendsto t).eventually_lt_const lt] with u hu
  rcases le_total |(w u).1| |(w u).2| with le | ge
  · exact (max_eq_right le).symm.trans (mn u)
  · exact False.elim (hu.ne ((max_eq_left ge).symm.trans (mn u)))

end
end Tame.Cylinder
