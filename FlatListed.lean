module

public import BasePlane

@[expose] public section

/-! A planar neighborhood at the rear chord gives a plane on the
countable support list whenever its line contains no straight subarc. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

private theorem spans_with_normal {A B C n : Space} (nz : B - A ≠ 0)
    (off : C ∉ axisLine A (B - A)) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (a : H A = d) (b : H B = d) (c : H C = d) (hn : H n = 1) :
    Submodule.span ℝ {B - A, C - A, n} = ⊤ := by
  let M := Submodule.span ℝ {B - A, C - A}
  let N := Submodule.span ℝ {B - A, C - A, n}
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
  have strict : M < N := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp [insert_subset_iff])) ?_
    intro eq
    have mem : n ∈ M := eq.symm ▸ (show n ∈ N from Submodule.subset_span (by simp))
    exact one_ne_zero (hn.symm.trans (sub mem))
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  by_contra ne
  have bound := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top, finrank_euclideanSpace_fin] at bound
  change Module.finrank ℝ N < 3 at bound
  omega

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

/-- Two distinct frame vertices determine the whole line of a completed
collinear frame, so every plane containing them carries the frame. -/
theorem line_in_plane_of_two (co : Completed K hw hs x) (cf : CollinearFrame K hw hs x)
    {P : Set Space} (p : P ∈ Support.planes K) {i j : Fin 4} (ij : i ≠ j)
    (a : vertices K w x i ∈ P) (b : vertices K w x j ∈ P) : Carries K w x P := by
  obtain ⟨H,d,t,n,rfl,_⟩ := p
  change H (vertices K w x i) = d at a
  change H (vertices K w x j) = d at b
  intro k
  have on := cf k
  have line : axisLine (vertices K w x i) (vertices K w x j - vertices K w x i) =
      through K (wz K hw hs x) := chord_line (cf i) (cf j) (co.distinct.ne ij)
  rw [← line] at on
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp on
  change H (vertices K w x k) = d
  apply sub_eq_zero.mp
  rw [← a,← map_sub,← hr,map_smul,map_sub,b,a,sub_self,smul_zero]

/-- The chord endpoints and a nearby point off their line give three
noncollinear local contacts with the same plane. -/
theorem Attached.listed_of_collinear {P : Set Space} (ap : Attached K hw hs x P)
    (good : GoodRear K hw hs x) (cf : CollinearFrame K hw hs x) : P ∈ Support.planes K := by
  obtain ⟨H,d,hn,rfl⟩ := ap.plane
  have h := ap.flat cf
  let P := {y | H y = d}
  obtain ⟨a,b,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds (h 2))
  obtain ⟨u,inside,lt⟩ := exists_between up
  obtain ⟨s,hs',off⟩ : ∃ s ∈ Icc (clock w x 2) u, K.curve s ∉ through K (wz K hw hs x) := by
    by_contra! all
    exact good cf (rational_of_arc K _ inside all)
  have hi : s ∈ interior (K.curve ⁻¹' P) := sub ⟨lo.trans_le hs'.1,hs'.2.trans_lt lt⟩
  let t : Fin 3 → ℝ := ![clock w x 2,clock w x 3,s]
  have ht (i) : t i ∈ interior (K.curve ⁻¹' P) := by
    fin_cases i
    · exact h 2
    · exact h 3
    · exact hi
  have eq (i) : H (K.curve (t i)) = d :=
    (show t i ∈ K.curve ⁻¹' P from interior_subset (ht i))
  obtain ⟨n,unit⟩ := surjective_of_nonzero_of_finrank_eq_one (K := ℝ) (by simp) hn 1
  refine ⟨LinearMap.toContinuousLinearMap H,d,t,n,rfl,unit,?_,eq,?_⟩
  · rw [wz_line] at off
    exact spans_with_normal (chord_ne K hw hs x) off H d (eq 0) (eq 1) (eq 2) unit
  intro i
  left
  filter_upwards [mem_interior_iff_mem_nhds.mp (ht i)] with u hu
  exact (show H (K.curve u) = d from hu).ge

theorem flat_listed (good : GoodRear K hw hs x) (cf : CollinearFrame K hw hs x)
    (flat : FlatFrame K w x) : ∃ P ∈ Support.planes K, Carries K w x P := by
  obtain ⟨H,d,hn,h⟩ := flat
  have ap := attach_flat (hw := hw) (hs := hs) (P := {y | H y = d}) ⟨H,d,hn,rfl⟩ h
  exact ⟨_,ap.listed_of_collinear good cf,ap.onFrame⟩

end
end Tame.Ray.Box
