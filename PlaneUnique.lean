module

public import SparsePlane

@[expose] public section

/-!
# Uniqueness of the plane on a selected frame

The chord WZ and one point off its line determine the plane. For a
collinear frame, the extra point can be taken in a shared planar arc
because the rear line carries no straight subarc.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

private theorem ker_of_three {A B C : Space} (nz : B - A ≠ 0)
    (off : C ∉ axisLine A (B - A)) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (hn : H ≠ 0)
    (a : H A = d) (b : H B = d) (c : H C = d) :
    Submodule.span ℝ {B - A, C - A} = H.ker := by
  let M := Submodule.span ℝ {B - A, C - A}
  have dim : 1 < Module.finrank ℝ M := by
    rw [← finrank_span_singleton (K := ℝ) nz]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro eq
    apply off
    change C - A ∈ Submodule.span ℝ {B - A}
    rw [eq]
    exact Submodule.subset_span (by simp)
  have sub : M ≤ H.ker := by
    apply Submodule.span_le.mpr
    rintro y (rfl | hy)
    · simp [a,b]
    · obtain rfl : y = C - A := hy
      simp [a,c]
  have proper : H.ker ≠ ⊤ := fun eq => hn (LinearMap.ker_eq_top.mp eq)
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top, finrank_euclideanSpace_fin] at strict
  have bound := Submodule.finrank_mono sub
  have eq : M = H.ker := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  exact eq

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

private theorem plane_of_wz {C : Space} (off : C ∉ through K (wz K hw hs x))
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e)
    (hc : H C = d) (gc : G C = e) : {y | H y = d} = {y | G y = e} := by
  let V := vertices K w x
  have nz : V 3 - V 2 ≠ 0 := chord_ne K hw hs x
  rw [wz_line] at off
  have eq : H.ker = G.ker :=
    (ker_of_three nz off H d hn (h 2) (h 3) hc).symm.trans
      (ker_of_three nz off G e gn (g 2) (g 3) gc)
  ext y
  have iff : y - C ∈ H.ker ↔ y - C ∈ G.ker := by rw [eq]
  simpa only [Set.mem_setOf_eq,LinearMap.mem_ker,map_sub,hc,gc,sub_eq_zero] using iff

theorem frame_unique (off : ¬ CollinearFrame K hw hs x)
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e) :
    {y | H y = d} = {y | G y = e} := by
  unfold CollinearFrame at off
  obtain ⟨j,hj⟩ := not_forall.mp off
  exact plane_of_wz hj H G d e hn gn h g (h j) (g j)

theorem flat_unique_at (good : GoodRear K hw hs x) (line : CollinearFrame K hw hs x)
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e)
    (j : Fin 4) (hi : clock w x j ∈ interior (K.curve ⁻¹' {y | H y = d}))
    (gi : clock w x j ∈ interior (K.curve ⁻¹' {y | G y = e})) :
    {y | H y = d} = {y | G y = e} := by
  obtain ⟨a,b,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hi) (mem_interior_iff_mem_nhds.mp gi))
  obtain ⟨u,inside,lt⟩ := exists_between up
  by_contra ne
  apply good line
  apply rational_of_arc K _ inside
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := sub (show t ∈ Ioo a b from ⟨lo.trans_le ht.1,ht.2.trans_lt lt⟩)
  by_contra off
  exact ne (plane_of_wz off H G d e hn gn h g ht₁ ht₂)

theorem flat_unique (good : GoodRear K hw hs x) (line : CollinearFrame K hw hs x)
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, clock w x j ∈ interior (K.curve ⁻¹' {y | H y = d}))
    (g : ∀ j, clock w x j ∈ interior (K.curve ⁻¹' {y | G y = e})) :
    {y | H y = d} = {y | G y = e} := by
  refine flat_unique_at good line H G d e hn gn ?_ ?_ 0 (h 0) (g 0)
  · intro j
    rw [← clock_vertices]
    exact (show clock w x j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset (h j))
  · intro j
    rw [← clock_vertices]
    exact (show clock w x j ∈ K.curve ⁻¹' {y | G y = e} from interior_subset (g j))

end
end Tame.Ray.Box

