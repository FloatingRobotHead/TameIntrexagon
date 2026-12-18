module

public import Tame.Statement
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A frame cut by a transverse line

D is constant along FG and separates E from that line. The coordinate
L separates F and G. The height H supplies the remaining direction.
-/
namespace Tame.Triangle

theorem slice_frame {E F G M : Space} {H L D : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hf : H F = d) (hg : H G = d)
    (line : D F = D G) (apart : D E ≠ D G) (sep : L F ≠ L G) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ ∧
    ∀ x y : Space, H x = H y → L x = L y → D x = D y → x = y := by
  let W := Submodule.span ℝ {M-E,F-E,G-E}
  let V := W ⊓ H.ker
  have vF : F-E ∈ V := ⟨Submodule.subset_span (by simp), by simp [hf, he]⟩
  have vG : G-E ∈ V := ⟨Submodule.subset_span (by simp), by simp [hg, he]⟩
  have edge : F-G ∈ V := by simpa using V.sub_mem vF vG
  have nz : F-G ≠ 0 := sub_ne_zero.mpr fun h => sep (congrArg L h)
  have small : Submodule.span ℝ {F-G} < V := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr edge)) ?_
    intro eq
    have sub : Submodule.span ℝ {F-G} ≤ D.ker :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [line]))
    rw [eq] at sub
    exact apart (Eq.symm (sub_eq_zero.mp (by simpa using (LinearMap.mem_ker.mp (sub vG)))))
  have big : V < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have vm : M-E ∈ V := by rw [eq]; exact Submodule.subset_span (by simp)
    exact off (by simpa [he,sub_eq_zero] using (LinearMap.mem_ker.mp vm.2))
  have span : W = ⊤ := by
    have one := Submodule.finrank_lt_finrank_of_lt small
    rw [finrank_span_singleton (K := ℝ) nz] at one
    have two := Submodule.finrank_lt_finrank_of_lt big
    by_contra out
    have three := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr out)
    rw [finrank_top,finrank_euclideanSpace_fin] at three
    omega
  refine ⟨span,?_⟩
  intro x y height station cross
  have mem : x-y ∈ W := by rw [span]; exact Submodule.mem_top
  obtain ⟨a,b,c,h⟩ := Submodule.mem_span_triple.mp mem
  have ha : a = 0 := by
    have hh := congrArg H h
    simp only [map_add,map_smul,map_sub,smul_eq_mul,height,he,hf,hg,
      sub_self,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr off)
  subst a
  rw [zero_smul,zero_add] at h
  have sum : b+c = 0 := by
    have hd := congrArg D h
    simp only [map_add,map_smul,map_sub,smul_eq_mul,cross,sub_self,line,← add_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr apart.symm)
  have cb : c = -b := by linarith
  rw [cb,neg_smul,← sub_eq_add_neg,← smul_sub,sub_sub_sub_cancel_right] at h
  have hb : b = 0 := by
    have hl := congrArg L h
    simp only [map_smul,map_sub,smul_eq_mul,station,sub_self] at hl
    exact (mul_eq_zero.mp hl).resolve_right (sub_ne_zero.mpr sep)
  rw [hb,zero_smul] at h
  exact sub_eq_zero.mp h.symm

end Tame.Triangle
