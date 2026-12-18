module

public import Tame.TriangleTest

@[expose] public section

/-!
# Resolving a crossing by moving the first vertex

A linear functional annihilating the crossing plane determines the sign
of the motion. Parametrize the displacement so the signed first coordinate
of V is exactly the step size times the fourth coordinate.
-/
namespace Tame.Arc
open Triangle Filter Topology

theorem move_tip {A T S Z W V n : Space} {a z w C j l r : ℝ}
    (span : Submodule.span ℝ {T-A,Z-A,W-A}=⊤) (ha : 0 < a) (hz : 0 < z) (hw : 0 < w)
    (hC : 0 < C) (hj : 0 < j) (hl : 0 < l) (hr : 0 < r)
    (sumd : z+w-a=1) (sumv : -C+j+l+r=1)
    (hd : V = z • W + w • Z - a • A)
    (hv : S = (-C) • T + j • V + l • W + r • ((z/(z+w)) • W + (w/(z+w)) • Z))
    (off : n ∉ Submodule.span ℝ {Z-A,W-A}) {δ : ℝ} (pd : 0 < δ) :
    ∃ x : ℝ, 0 < δ+x ∧ TrefoilHexagon ![A+x • n,T,S,Z,W,V] := by
  obtain ⟨H,hn,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem off inferInstance
  have zero {x : Space} (mem : x ∈ Submodule.span ℝ {Z-A,W-A}) : H x = 0 := by
    have h : H x ∈ Submodule.map H (Submodule.span ℝ {Z-A,W-A}) := ⟨x,mem,rfl⟩
    rwa [kill, Submodule.mem_bot] at h
  have hZ : H (Z-A) = 0 := zero (Submodule.subset_span (by simp))
  have hW : H (W-A) = 0 := zero (Submodule.subset_span (by simp))
  have hT : H (T-A) ≠ 0 := by
    intro h
    have mem : n ∈ Submodule.span ℝ {T-A,Z-A,W-A} := by rw [span]; exact Submodule.mem_top
    obtain ⟨i,k,b,e⟩ := Submodule.mem_span_triple.mp mem
    exact hn (by rw [←e]; simp only [map_add,map_smul,h,hZ,hW,smul_zero,add_zero])
  have hV : H (V-A) = 0 := by
    have e : V-A = z • (W-A) + w • (Z-A) := by
      rw [hd,show a = z+w-1 by linarith only [sumd]]
      module
    rw [e, map_add, map_smul, map_smul, hW, hZ, smul_zero, smul_zero, add_zero]
  let x (t : ℝ) := -t * H (T-A) / H n
  let F (t : ℝ) := A + x t • n
  have cx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous x := (continuous_id.neg.mul continuous_const).div_const _
    simpa [x] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have ca : Tendsto F (𝓝[>] 0) (𝓝 A) := by
    simpa only [F,zero_smul,add_zero] using (cx.smul_const n).const_add A
  have test := triangle_resolution span ha hz hw hC hj hl hr sumd sumv hd hv ca
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  have frame : Tendsto (fun t => (F t,T,Z,W)) (𝓝[>] 0) (𝓝 (A,T,Z,W)) :=
    ca.prodMk_nhds tendsto_const_nhds
  have cc := tendsto_coeff span ca tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds (tendsto_const_nhds (x := V))
  rw [(nom_eq span hz hw sumd sumv hd hv).2] at cc
  have positive := cc.snd_nhds.snd_nhds.snd_nhds.eventually_const_lt ha
  have dx : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < δ + x t :=
    (cx.const_add δ).eventually_const_lt (by simpa using pd)
  obtain ⟨t,pt,dp,sp,cp,_,resolve⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (dx.and ((frame.eventually (eventually_span span)).and
      (positive.and test)))).exists
  refine ⟨x t,dp,resolve ?_⟩
  change Submodule.span ℝ {T-F t,Z-F t,W-F t} = ⊤ at sp
  have hF : H (F t - A) = -t * H (T-A) := by
    rw [show F t - A = x t • n by dsimp [F]; abel, map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hn
  have eq := value_of_point (A := F t) (U := T) (W := Z) (Z := W) H (H A) (coeff_normal (F t) T Z W V)
  rw [point_coeff sp, ←map_sub, ←map_sub, ←map_sub, ←map_sub, ←map_sub,
    hV,hW,hZ,hF,mul_zero,mul_zero,add_zero,add_zero] at eq
  have e : (coeff (F t) T Z W V).1 = (coeff (F t) T Z W V).2.2.2*t := by
    apply mul_right_cancel₀ hT
    linear_combination eq
  rw [e]
  exact mul_pos cp pt

end Tame.Arc
