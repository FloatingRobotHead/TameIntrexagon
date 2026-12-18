module
public import TetraStar
public import ChartPatch

/-!
# Boundary purity at the top level

A maximal boundary face of dimension at most one would give a
continuous injective real coordinate on a planar neighborhood. On
a small square around its center, the difference of the values at
opposite points changes sign, contradicting injectivity.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Metric Filter
noncomputable section

theorem no_plane_line {p : Plane} {U : Set Plane} (hu : U ∈ 𝓝 p)
    (f : Plane → ℝ) (c : ContinuousOn f U) (inj : InjOn f U) : False := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp hu
  let x := fun t => (r/2) • squareParam t
  have cx : Continuous x := by
    have hh := squareParam_cont.const_smul (r/2)
    exact hh
  have norm (t) (ht : t ∈ Icc (0:ℝ) (1/2)) : ‖x t‖ = r/2 := by
    have h := squareParam_mem ⟨ht.1,ht.2.trans (by norm_num)⟩
    rw [mem_sphere,dist_zero_right] at h
    unfold x
    rw [norm_smul,Real.norm_of_nonneg (half_pos pos).le,h,mul_one]
  have plus : MapsTo (fun t => p + x t) (Icc 0 (1/2)) U := fun t ht =>
    sub (by rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm t ht]; exact half_lt_self pos)
  have minus : MapsTo (fun t => p - x t) (Icc 0 (1/2)) U := fun t ht =>
    sub (by rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm t ht]
            exact half_lt_self pos)
  let g := fun t => f (p + x t) - f (p - x t)
  have cg : ContinuousOn g (Icc 0 (1/2)) :=
    (c.comp (continuous_const.add cx).continuousOn plus).sub
      (c.comp (continuous_const.sub cx).continuousOn minus)
  have neg : x (1/2) = - x 0 := by
    unfold x
    rw [← smul_neg]
    congr 1
    norm_num [squareParam]
  have swap : g (1/2) = -g 0 := by
    unfold g
    rw [neg,sub_neg_eq_add,← sub_eq_add_neg,neg_sub]
  have hit : (0:ℝ) ∈ g '' Icc 0 (1/2) := by
    rcases le_total (g 0) 0 with h|h
    · exact isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr (by norm_num))
        (right_mem_Icc.mpr (by norm_num)) cg ⟨h,by rw [swap]; linarith⟩
    exact isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr (by norm_num))
      (left_mem_Icc.mpr (by norm_num)) cg ⟨by rw [swap]; linarith,h⟩
  obtain ⟨t,ht,z⟩ := hit
  have eq : p + x t = p - x t := inj (plus ht) (minus ht) (sub_eq_zero.mp z)
  have zero : (2:ℝ) • x t = 0 := by
    rw [two_smul,← add_left_cancel_iff (a := p),← add_assoc,eq,sub_add_cancel,add_zero]
  have nz := (smul_eq_zero.mp zero).resolve_left two_ne_zero
  exact (half_pos pos).ne' ((norm t ht).symm.trans (by rw [nz,norm_zero]))

private theorem boundary_no_line {X : Type} [TopologicalSpace X] {E : Set X} {y : X}
    (hy : y ∈ E) (chart : BoundaryChartAt E y) {U : Set X} (near : U ∈ 𝓝 y)
    (f : X → ℝ) (cf : Continuous f) (inj : InjOn f (E ∩ U)) : False := by
  obtain ⟨e,src,bd⟩ := chart
  have tgt := e.map_source src
  let j := fun p : Plane => (⟨(p,0),show (0:ℝ) ≤ 0 from le_rfl⟩ : HalfSpace3)
  have cj : Continuous j := (continuous_id.prodMk continuous_const).subtype_mk _
  have eq : j (e y).val.1 = e y := Subtype.ext (Prod.ext rfl ((bd y src).mp hy).symm)
  let A := j ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have a : A ∈ 𝓝 (e y).val.1 := by
    apply cj.continuousAt
    rw [eq]
    exact inter_mem (e.open_target.mem_nhds tgt)
      (e.continuousAt_symm tgt (by rwa [e.left_inv src]))
  have c : ContinuousOn (e.symm ∘ j) A :=
    e.continuousOn_symm.comp cj.continuousOn (fun _ h => h.1)
  have mem (p : Plane) (hp : p ∈ A) : e.symm (j p) ∈ E ∩ U := by
    refine ⟨(bd _ (e.map_target hp.1)).mpr ?_,hp.2⟩
    rw [e.right_inv hp.1]
  apply no_plane_line a (f ∘ e.symm ∘ j) (cf.comp_continuousOn c)
  intro p hp q hq h
  have k := inj (mem p hp) (mem q hq) h
  exact congrArg (fun z : HalfSpace3 => z.val.1) (e.symm.injOn hp.1 hq.1 k)

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

/-- A coordinate distinguishes points supported on a fixed edge. -/
private theorem edge_coordinate {s : Set D.V} (small : s.ncard ≤ 2) {i : D.V} (hi : i ∈ s)
    {x y : H.B.X} (hx : ∀ j, x ∈ D.star j → j ∈ s) (hy : ∀ j, y ∈ D.star j → j ∈ s)
    (eq : (D.e.symm x).val i = (D.e.symm y).val i) : x = y := by
  apply D.e.symm.injective
  ext j
  by_cases e : j = i
  · exact e.symm ▸ eq
  have zero (z : H.B.X) (hz : ∀ k, z ∈ D.star k → k ∈ s) (k : D.V)
      (out : k ∉ s) : (D.e.symm z).val k = 0 :=
    by_contra (fun n => out (hz k ((D.in_star_iff z k).mpr n)))
  by_cases hj : j ∈ s
  · have inc : ({i,j} : Set D.V) ⊆ s := by
      rintro k (rfl|rfl)
      · exact hi
      exact hj
    have full := eq_of_subset_of_ncard_le inc (small.trans_eq (ncard_pair (Ne.symm e)).symm)
    have pair (z : H.B.X) (hz : ∀ k, z ∈ D.star k → k ∈ s) :
        (D.e.symm z).val i + (D.e.symm z).val j = 1 := by
      rw [← Fintype.sum_eq_add i j (Ne.symm e) (fun k h =>
        zero z hz k (by rw [← full]; simp [h.1,h.2]))]
      exact D.K.total _ (D.e.symm z).property
    exact add_left_cancel (a := (D.e.symm x).val i)
      ((pair x hx).trans (by rw [eq,pair y hy]))
  rw [zero x hx j hj,zero y hy j hj]

theorem boundary_pure (charts : HasBoundaryCharts H.interiorSetᶜ) (x : H.B.X)
    (hx : x ∈ H.interiorSetᶜ) :
    ∃ y ∈ H.interiorSetᶜ, (∀ i, x ∈ D.star i → y ∈ D.star i) ∧
      {i | y ∈ D.star i}.ncard = 3 := by
  classical
  let supp := fun y : H.B.X => {i | y ∈ D.star i}
  let S := {y ∈ H.interiorSetᶜ | supp x ⊆ supp y}
  obtain ⟨y,⟨hy,inc⟩,maximal⟩ := Set.Finite.exists_maximalFor' supp S (toFinite _)
    ⟨x,hx,Subset.rfl⟩
  refine ⟨y,hy,fun _ m => inc m,?_⟩
  have le : (supp y).ncard ≤ 3 := by
    rw [show supp y = {i | (D.e.symm y).val i ≠ 0} from Set.ext (D.in_star_iff y)]
    exact D.bdim _ (by rwa [D.e.apply_symm_apply])
  change (supp y).ncard = 3
  by_contra ne
  have small : (supp y).ncard ≤ 2 := by omega
  obtain ⟨i,hi⟩ := D.K.star_exists D.e y
  have sub (z) (hz : z ∈ H.interiorSetᶜ ∩ {z | ∀ k, y ∈ D.star k → z ∈ D.star k}) :
      ∀ k, z ∈ D.star k → k ∈ supp y := by
    have yz : supp y ⊆ supp z := fun k h => hz.2 k h
    exact fun _ h => maximal ⟨hz.1,inc.trans yz⟩ yz h
  exact boundary_no_line hy (charts _ hy) (D.stars_near y)
    (fun z => (D.e.symm z).val i) ((continuous_apply i).comp D.e.symm.continuous.subtype_val)
    (fun a ha b hb => D.edge_coordinate small hi (sub a ha) (sub b hb))

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
