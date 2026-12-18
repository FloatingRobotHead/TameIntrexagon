module

public import Tame.Statement
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Full dimension at a piercing

A lies off the plane of T,S,Z. Within that plane F separates Z from
the line TS. The two affine incidence equations put all three
independent differences in the frame used by the triangle test.
-/
namespace Tame.Arc

theorem full_span {A T S Z W V : Space} {H F G : Space →ₗ[ℝ] ℝ} {d e : ℝ}
    (ha : H A ≠ d) (ht : H T = d) (hs : H S = d) (hz : H Z = d)
    (ft : F T = e) (fs : F S = e) (fz : F Z ≠ e) (gt : G S ≠ G T)
    {a z w C j l r : ℝ} (sumd : z+w-a=1) (sumv : -C+j+l+r=1) (zw : z+w ≠ 0)
    (hd : V = z • W + w • Z - a • A)
    (hv : S = (-C) • T + j • V + l • W + r • ((z/(z+w)) • W + (w/(z+w)) • Z)) :
    Submodule.span ℝ {T-A,Z-A,W-A} = ⊤ := by
  let M := Submodule.span ℝ {T-A,Z-A,W-A}
  have t : T-A ∈ M := Submodule.subset_span (by simp)
  have u : Z-A ∈ M := Submodule.subset_span (by simp)
  have v : W-A ∈ M := Submodule.subset_span (by simp)
  have vrel : V-A ∈ M := by
    have eq : V-A = z • (W-A) + w • (Z-A) := by
      calc
        V-A = V - (z+w-a) • A := by rw [sumd, one_smul]
        _ = _ := by rw [hd]; module
    rw [eq]
    exact M.add_mem (M.smul_mem _ v) (M.smul_mem _ u)
  have srel : S-A ∈ M := by
    have mix : z/(z+w)+w/(z+w) = 1 := by rw [← add_div, div_self zw]
    have eq : S-A = (-C) • (T-A) + j • (V-A) + l • (W-A) +
        r • ((z/(z+w)) • (W-A) + (w/(z+w)) • (Z-A)) := by
      calc
        S-A = S - (-C+j+l+r*(z/(z+w)+w/(z+w))) • A := by
          rw [mix,mul_one,sumv,one_smul]
        _ = _ := by rw [hv]; module
    rw [eq]
    exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ t) (M.smul_mem _ vrel))
      (M.smul_mem _ v)) (M.smul_mem _ (M.add_mem (M.smul_mem _ v) (M.smul_mem _ u)))
  let P := M ⊓ H.ker
  have st : S-T ∈ P :=
    ⟨by simpa using M.sub_mem srel t, by simp [hs,ht]⟩
  have zt : Z-T ∈ P :=
    ⟨by simpa using M.sub_mem u t, by simp [hz,ht]⟩
  have stage₁ : Submodule.span ℝ {S-T} < P := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr st)) ?_
    intro eq
    have sub : Submodule.span ℝ {S-T} ≤ F.ker :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [fs,ft]))
    rw [eq] at sub
    exact fz (by simpa [ft,sub_eq_zero] using sub zt)
  have stage₂ : P < M := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have mem : T-A ∈ P := eq.symm ▸ t
    exact ha (Eq.symm (by simpa [ht,sub_eq_zero] using mem.2))
  have ne : S-T ≠ 0 := sub_ne_zero.mpr (fun h => gt (congrArg G h))
  have dim₁ := Submodule.finrank_lt_finrank_of_lt stage₁
  rw [finrank_span_singleton (K := ℝ) ne] at dim₁
  have dim₂ := Submodule.finrank_lt_finrank_of_lt stage₂
  change M = ⊤
  by_contra h
  have dim₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, finrank_euclideanSpace_fin] at dim₃
  omega

end Tame.Arc
