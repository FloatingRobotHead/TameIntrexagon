module

public import CylinderSide

@[expose] public section

/-! A double square-polar chart has regular coordinate changes on every
open patch, regardless of how the two adjacent shells are aligned. -/
namespace Tame.Cylinder
open Set Filter Topology
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1:ℝ)

def cycleAxes : Total ≃L[ℝ] Total :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans (ContinuousLinearEquiv.prodComm ℝ ℝ P)

def input (A B : ℝ) (p : Total) : Total := (p.1,A*p.2+B)

theorem input_good (x : Total) (A B : ℝ) (h : A ≠ 0) : GoodAt x (input A B) := by
  let L := (ContinuousLinearEquiv.refl ℝ P).prodCongr (GoodAt.scaleAxis A h)
  refine ((GoodAt.translate _ (0,B)).comp (GoodAt.linear x L)).congr ?_
  exact Eventually.of_forall (fun p => Prod.ext (add_zero p.1) rfl)

def shift (c : ℝ) (p : Total) : Total := ((c,0) + p.1,p.2)

theorem shift_good (x : Total) (c : ℝ) : GoodAt x (shift c) := by
  refine (GoodAt.translate x ((c,0),0)).congr ?_
  exact Eventually.of_forall (fun p => Prod.ext (add_comm _ _) (add_zero _))

def twoStages (w : ℝ → P) (c A B : ℝ) : Total → Total :=
  stage w ∘ cycleAxes.symm ∘ shift c ∘ stage w ∘ cycleAxes ∘ input A B

theorem stages_good (w : ℝ → P) (cw : Continuous w) (iw : IsLocallyInjective w)
    (c A B : ℝ) (hA : A ≠ 0) (x : Total) (s : Side w x.1.1) (t : Side w x.1.2) :
    GoodAt x (twoStages w c A B) := by
  unfold twoStages
  refine GoodAt.comp (stage_good cw iw _ s) ?_
  refine GoodAt.comp (GoodAt.linear _ cycleAxes.symm) ?_
  refine GoodAt.comp (shift_good _ c) ?_
  refine GoodAt.comp (stage_good cw iw _ t) ?_
  exact GoodAt.comp (GoodAt.linear _ cycleAxes) (input_good x A B hA)

theorem stages_cont (w : ℝ → P) (cw : Continuous w) (c A B : ℝ) :
    Continuous (twoStages w c A B) := by
  have cs : Continuous (stage w) :=
    ((Real.continuous_exp.comp continuous_fst.snd).smul
      (cw.comp continuous_fst.fst)).prodMk continuous_snd
  have ci : Continuous (input A B) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
  have ch : Continuous (shift c) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  exact cs.comp (cycleAxes.symm.continuous.comp
    (ch.comp (cs.comp (cycleAxes.continuous.comp ci))))

theorem patch_of_good {s : Base → Space} {V : Set Space} (op : IsOpen V)
    {p : Total} (hp : s (cover p) ∈ V)
    (h : GoodAt p (coord ∘ s ∘ cover)) :
    ∃ (W : Set Space) (A : Space ≃ₜ Space), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      PreservesRound A ∧ ∀ x ∈ W, s (project (A x)) = x := by
  obtain ⟨H,g,e⟩ := h
  let A := (realize H).symm
  let y := s (cover p)
  have atp : coord (A y) = p := by
    have eq : H p = coord y := e.self_of_nhds
    change coord (coord.symm (H.symm (coord y))) = p
    rw [coord.apply_symm_apply,← eq,H.symm_apply_apply]
  have tr : Tendsto (coord ∘ A) (𝓝 y) (𝓝 p) := by
    simpa only [Function.comp_apply,atp] using (coord.continuous.comp A.continuous).tendsto y
  have agree : ∀ᶠ z in 𝓝 y, z ∈ V ∧ s (project (A z)) = z := by
    filter_upwards [op.mem_nhds hp,e.comp_tendsto tr] with z hz he
    refine ⟨hz,coord.injective (he.symm.trans ?_)⟩
    change H (coord (coord.symm (H.symm (coord z)))) = coord z
    rw [coord.apply_symm_apply,H.apply_symm_apply]
  obtain ⟨W,sub,o,hy⟩ := mem_nhds_iff.mp agree
  exact ⟨W,A,o,⟨y,hy⟩,fun _ hz => (sub hz).1,g.symm,fun _ hz => (sub hz).2⟩

theorem tube_patches (u : 𝕋 → P) (cu : Continuous u) (iu : Function.Injective u)
    (nu : ∀ t, ‖u t‖ = 1) (c A B : ℝ) (nz : A ≠ 0) :
    ChartPatches (tube u c A B) := by
  let w (t : ℝ) := u t
  have cw : Continuous w := cu.comp (AddCircle.continuous_mk' (1:ℝ))
  have nw (t) : ‖w t‖ = 1 := nu _
  have iw : IsLocallyInjective w := by
    intro t
    obtain ⟨V,o,h,i⟩ := (AddCircle.isLocalHomeomorph_coe (1:ℝ)).isLocallyInjective t
    exact ⟨V,o,h,fun _ hx _ hy eq => i hx hy (iu eq)⟩
  let F := tube u c A B ∘ cover
  have he : coord ∘ F = twoStages w c A B := by
    funext p
    exact coord.apply_symm_apply _
  have cf : Continuous F := by
    apply coord.toHomeomorph.isEmbedding.continuous_iff.mpr
    change Continuous (coord ∘ F)
    rw [he]
    exact stages_cont _ cw _ _ _
  intro V op ne sub
  obtain ⟨z,hz⟩ := ne
  obtain ⟨q,_,rfl⟩ := sub hz
  obtain ⟨⟨⟨a,b⟩,d⟩,rfl⟩ := cover_surj q
  have one : Continuous (fun t => F ((t,b),d)) :=
    cf.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  obtain ⟨a',ha,sa⟩ := side_near cw nw
    ((one.tendsto a).eventually (op.eventually_mem hz))
  have two : Continuous (fun t => F ((a',t),d)) :=
    cf.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  obtain ⟨b',hb,sb⟩ := side_near cw nw
    ((two.tendsto b).eventually (op.eventually_mem ha))
  refine patch_of_good (s := tube u c A B) (p := ((a',b'),d)) op hb ?_
  change GoodAt _ (coord ∘ F)
  rw [he]
  exact stages_good w cw iw _ _ _ nz _ sa sb

end
end Tame.Cylinder
