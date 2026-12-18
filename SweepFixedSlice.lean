module

public import SweepMixedCross
public import SweepCrossing
public import PlanarPentagon

@[expose] public section

/-!
# The fixed endpoint case of the alternating triple

Choose Y on the open segment EP once, inside the neighborhood in which
the rear crossing persists. The transverse gap at Q tends to zero on the
side of E. The corresponding edge of the slice tends to a nonzero value
on that side, so the strict inequalities hold for every late pair.
-/

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem fixed_slice {q r v t : ℕ → ℝ} {z y V T : ℝ}
    (hv : 0 < V) (hy : y < V) (ht : V < T) (hz : z ≠ 0)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (cq : Tendsto q atTop (𝓝 0)) (cr : Tendsto r atTop (𝓝 0))
    (sign : ∀ᶠ i in atTop, 0 < z * (q i - r i)) :
    ∀ᶠ i in atTop, y < v i ∧ 0 < v i ∧ v i < t i ∧
      (q i-r i)*v i ∈ uIoo 0 ((z-r i*y)*(t i-v i)/(t i-y)) := by
  have gap : Tendsto (fun i => (q i-r i)*v i) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, Function.comp_def, sub_zero,zero_mul] using (cq.sub cr).mul cv
  have ty := sub_pos.mpr (hy.trans ht)
  have bound : Tendsto (fun i => (z-r i*y)*(t i-v i)/(t i-y))
      atTop (𝓝 (z*(T-V)/(T-y))) := by
    have hh := (((cr.mul_const y).const_sub z).mul (ct.sub cv)).div (ct.sub_const y) ty.ne'
    change Tendsto (fun i => (z-r i*y)*(t i-v i)/(t i-y)) atTop (𝓝 ((z-0*y)*(T-V)/(T-y))) at hh
    simpa only [zero_mul,sub_zero] using hh
  have strict : 0 < z * (z*(T-V)/(T-y) - 0) := by
    rw [sub_zero,← mul_div_assoc,← mul_assoc,← sq]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hz) (sub_pos.mpr ht)) ty
  have near := ((bound.sub gap).const_mul z).eventually_const_lt strict
  filter_upwards [cv.eventually_const_lt hy,cv.eventually_const_lt hv,
    (ct.sub cv).eventually_const_lt (sub_pos.mpr ht),sign,near] with i yi vi ti si ni
  refine ⟨yi,vi,sub_pos.mp ti,?_⟩
  have small := mul_pos si vi
  rw [mul_assoc] at small
  rcases mul_pos_iff.mp small with ⟨h,lo⟩ | ⟨h,lo⟩
  · exact mem_uIoo_of_lt lo (sub_pos.mp (pos_of_mul_pos_right ni h.le))
  · have e := mul_pos_iff.mp ni
    exact mem_uIoo_of_gt (sub_neg.mp ((e.resolve_left (fun a => h.not_gt a.1)).2)) lo

variable {C : Set Space} {P E Q₀ G₀ M : Space} {Q G : ℕ → Space}
    {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem fixed_pentagons (off : H M ≠ d) (he : H E = d) (hp : H P = d)
    (plane : ∀ F ∈ C, H F = d) (on : ∀ᶠ i in atTop, H (Q i) = d ∧ H (G i) = d)
    (cc : IsCompact C) (conn : IsPreconnected C)
    (straddle : (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)))
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (cq : Tendsto Q atTop (𝓝 Q₀)) (cg : Tendsto G atTop (𝓝 G₀))
    (aq : x (Q₀-P) = 0) (ag : x (G₀-P) = 0)
    (hv : 0 < l (Q₀-P)) (ht : l (Q₀-P) < l (G₀-P))
    (sg : ∀ᶠ i in atTop, 0 < x (E-P) * (slope l x P (Q i) - slope l x P (G i))) :
    ∀ᶠ i in atTop, ∃ F ∈ C, Triangle.StrictAt ![E,Q i,F,G i,P] M := by
  obtain ⟨U,hu,W,hw,meet⟩ := mem_nhds_prod_iff.mp
    (crossing_near cc conn straddle behind ag (hv.trans ht))
  let Y (c : ℝ) := c • E + (1-c) • P
  have cy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 P) := by
    have c : Continuous Y := by unfold Y; fun_prop
    simpa [Y] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have cl := l.continuous_of_finiteDimensional
  have cx := x.continuous_of_finiteDimensional
  have yl : Tendsto (fun c => l (Y c-P)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Pi.div_apply, Function.comp_def, sub_self,map_zero] using (cl.tendsto _).comp (cy.sub_const P)
  have hevent : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hyu : ∀ᶠ c in 𝓝[>] (0:ℝ), Y c ∈ U := cy hu
  obtain ⟨c,hc,mem,hy⟩ := (hevent.and (hyu.and (yl.eventually_lt_const hv))).exists
  have signs : ∀ᶠ i in atTop, 0 < x (Y c-P) * (slope l x P (Q i) - slope l x P (G i)) := by
    have eq : Y c - P = c • (E-P) := by unfold Y; module
    filter_upwards [sg] with i hi
    rw [eq,map_smul,smul_eq_mul,mul_assoc]
    exact mul_pos hc.1 hi
  obtain ⟨_,positive⟩ := signs.exists
  have nonzero : x (Y c-P) ≠ 0 := left_ne_zero_of_mul (ne_of_gt positive)
  have cv : Tendsto (fun i => l (Q i-P)) atTop (𝓝 (l (Q₀-P))) :=
    (cl.tendsto _).comp (cq.sub_const P)
  have ct : Tendsto (fun i => l (G i-P)) atTop (𝓝 (l (G₀-P))) :=
    (cl.tendsto _).comp (cg.sub_const P)
  have sq : Tendsto (fun i => slope l x P (Q i)) atTop (𝓝 0) := by
    have hh := ((cx.tendsto _).comp (cq.sub_const P)).div cv hv.ne'
    change Tendsto (fun i => x (Q i-P) / l (Q i-P)) atTop (𝓝 (x (Q₀-P)/l (Q₀-P))) at hh
    simpa only [slope,aq,zero_div] using hh
  have sr : Tendsto (fun i => slope l x P (G i)) atTop (𝓝 0) := by
    have hh := ((cx.tendsto _).comp (cg.sub_const P)).div ct (hv.trans ht).ne'
    change Tendsto (fun i => x (G i-P) / l (G i-P)) atTop (𝓝 (x (G₀-P)/l (G₀-P))) at hh
    simpa only [slope,ag,zero_div] using hh
  have gw : ∀ᶠ i in atTop, G i ∈ W := cg hw
  filter_upwards [on,gw,fixed_slice hv hy ht nonzero cv ct sq sr signs]
    with i plane' gi hs
  obtain ⟨F,hF,line,lf⟩ := meet (a := (Y c,G i)) ⟨mem,gi⟩
  exact ⟨F,hF,sweep_cross off he plane'.1 (plane F hF) plane'.2 hp hc rfl line lf
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
