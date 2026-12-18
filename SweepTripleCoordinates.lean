module

public import SweepTripleExtract

@[expose] public section

/-!
# Choice of longitudinal and transverse coordinates

For a noncollinear limiting frame take the dual basis of the two
directions, extended to all of space. The area is then exactly one.
The alternative puts both rear vertices on the limiting axis.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem coordinates {U T : Space} (hu : U ≠ 0) (ht : T ∉ Submodule.span ℝ {U}) :
    ∃ l x : Space →ₗ[ℝ] ℝ, l U = 1 ∧ l T = 0 ∧ x U = 0 ∧ x T = 1 ∧ area l x U T = 1 := by
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  obtain ⟨b,hb,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have zero : b U = 0 := by
    have h : b U ∈ Submodule.map b (Submodule.span ℝ {U}) :=
      ⟨U,Submodule.subset_span (mem_singleton _),rfl⟩
    rw [eq] at h
    exact h
  let x := (b T)⁻¹ • b
  have xu : x U = 0 := by simp [x,zero]
  have xt : x T = 1 := by simp [x,hb]
  let l := a - a T • x
  have lu : l U = 1 := by simp [l,xu,ha]
  have lt : l T = 0 := by simp [l,xt]
  exact ⟨l,x,lu,lt,xu,xt,by simp [area,lu,lt,xu,xt]⟩

theorem frame_cases {A W Z : Space} {p : ℝ} (b : Bool)
    (ne : longitudinal A W Z p ≠ 0) :
    let U := longitudinal A W Z p
    let T := transverse W Z b
    (W - A ∈ Submodule.span ℝ {U} ∧ Z - A ∈ Submodule.span ℝ {U}) ∨
    ∃ l x : Space →ₗ[ℝ] ℝ, l U = 1 ∧ l T = 0 ∧ x U = 0 ∧ x T = 1 ∧ area l x U T = 1 := by
  let U := longitudinal A W Z p
  let S := Submodule.span ℝ {U}
  have u : U ∈ S := Submodule.subset_span (mem_singleton _)
  by_cases h : transverse W Z b ∈ S
  · have e : Z-W ∈ S := by
      cases b
      · exact (Submodule.neg_mem_iff S).mp h
      · exact h
    have ew : W-A = U - p • (Z-W) := by unfold U longitudinal; module
    have ez : Z-A = U + (1-p) • (Z-W) := by unfold U longitudinal; module
    exact Or.inl ⟨ew.symm ▸ S.sub_mem u (S.smul_mem p e),
      ez.symm ▸ S.add_mem u (S.smul_mem (1-p) e)⟩
  exact Or.inr (coordinates ne h)

end
end Tame.Ray.Box.ScaleArray.Sweep
