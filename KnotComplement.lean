module

public import ClassicKnots
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
namespace Tame.ClassicalKnots
open Set
private lemma annihilator (u : Space) :
    ∃ H : Space →ₗ[ℝ] ℝ, H ≠ 0 ∧ H u=0 := by
  let w : Unit → Space := fun _ => u
  let M := Submodule.span ℝ (range w)
  have small : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v:=w) eq
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨H,nz,sub⟩ := M.exists_le_ker_of_lt_top small
  exact ⟨H,nz,sub (Submodule.subset_span ⟨(),rfl⟩)⟩

theorem polygon_complement_dense {n : ℕ} [NeZero n] (v : Fin n → Space) :
    Dense (range (polygonMap v))ᶜ := by
  choose H nz vanish using fun i : Fin n => annihilator (v (i+1)-v i)
  have onto (i) : Function.Surjective (H i) := LinearMap.surjective_iff_ne_zero.mpr (nz i)
  have dense (i) : Dense ((H i) ⁻¹' ({H i (v i)} : Set ℝ)ᶜ) :=
    (dense_compl_singleton _).preimage ((H i).isOpenMap_of_finiteDimensional (onto i))
  have op (i) : IsOpen ((H i) ⁻¹' ({H i (v i)} : Set ℝ)ᶜ) :=
    isOpen_compl_singleton.preimage (H i).continuous_of_finiteDimensional
  apply (dense_iInter_of_isOpen op dense).mono
  intro x hx
  rintro ⟨⟨i,t⟩,rfl⟩
  have out := mem_iInter.mp hx i
  apply out
  have e := vanish i
  rw [map_sub,sub_eq_zero] at e
  change H i (edge (v i) (v (i+1)) t) = H i (v i)
  simp only [edge,map_add,map_smul,smul_eq_mul,e]
  ring

theorem tame_complement_dense (K : Knot) (ta : IsTame K) : Dense (range K.curve)ᶜ := by
  obtain ⟨n,v,H,_,image⟩ := ta
  have den := (polygon_complement_dense v).preimage H.isOpenMap
  apply den.mono
  intro x hx mem
  exact hx (image ▸ mem_image_of_mem H mem)
end Tame.ClassicalKnots
