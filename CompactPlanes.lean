module

public import SparsePlane

@[expose] public section

/-!
# Finitely many fixed planes on a compact family of records

A plane witnessing sparsity contains a neighborhood on the curve at
all but at most two of the six parameters. This stronger open condition
persists when the six times move. Four-point rigidity then keeps all
six points in the same plane locally.
-/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

variable {K : Knot} {Z : Type*} [TopologicalSpace Z] {S : Set Z} {t : Z → Fin 6 → ℝ}

/-- Each triple has at least one parameter in an open planar interval. -/
def sparsePatch (K : Knot) (t : Z → Fin 6 → ℝ) (P : Set Space) : Set Z :=
  {z | ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    t z i ∈ interior (K.curve ⁻¹' P) ∨ t z j ∈ interior (K.curve ⁻¹' P) ∨
      t z k ∈ interior (K.curve ⁻¹' P)}

theorem sparsePatch_open (K : Knot) (ct : Continuous t) (P : Set Space) :
    IsOpen (sparsePatch K t P) := by
  rw [isOpen_iff_mem_nhds]
  intro z good
  change ∀ᶠ u in 𝓝 z, ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    t u i ∈ interior (K.curve ⁻¹' P) ∨ t u j ∈ interior (K.curve ⁻¹' P) ∨
      t u k ∈ interior (K.curve ⁻¹' P)
  have near (i : Fin 6) (h : t z i ∈ interior (K.curve ⁻¹' P)) :
      ∀ᶠ u in 𝓝 z, t u i ∈ interior (K.curve ⁻¹' P) :=
    ((continuous_apply i).comp ct).continuousAt.eventually (isOpen_interior.mem_nhds h)
  simp only [eventually_all]
  intro i j k ij ik jk
  rcases good i j k ij ik jk with h|h|h
  · exact (near i h).mono fun _ hu => .inl hu
  · exact (near j h).mono fun _ hu => .inr (.inl hu)
  · exact (near k h).mono fun _ hu => .inr (.inr hu)

omit [TopologicalSpace Z] in
theorem mem_sparsePatch {P : Set Space} {z : Z} (cp : IsClosed P)
    (on : ∀ i, K.curve (t z i) ∈ P) (sp : SparseSix K (t z) P) :
    z ∈ sparsePatch K t P := by
  have active (i) (h : t z i ∉ interior (K.curve ⁻¹' P)) :
      K.curve (t z i) ∈ K.activeImage P := by
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp]
    exact ⟨on i,h⟩
  intro i j k ij ik jk
  by_contra! bad
  exact sp i j k ij ik jk (active i bad.1) (active j bad.2.1) (active k bad.2.2)

omit [TopologicalSpace Z] in
theorem sparsePatch_sparse {P : Set Space} {z : Z} (cp : IsClosed P)
    (good : z ∈ sparsePatch K t P) : SparseSix K (t z) P := by
  have no (i) (h : K.curve (t z i) ∈ K.activeImage P) :
      t z i ∉ interior (K.curve ⁻¹' P) := by
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp] at h
    exact h.2
  intro i j k ij ik jk hi hj hk
  exact (no k hk) (((good i j k ij ik jk).resolve_left (no i hi)).resolve_left (no j hj))

theorem compact_plane_patches (hc : IsCompact S) (ct : Continuous t)
    (sp : ∀ z ∈ S, SparsePlane K (t z)) :
    ∃ D : Set (Set Space), D.Finite ∧
      (∀ P ∈ D, ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ P = {y | H y = d}) ∧
      S ⊆ ⋃ P ∈ D, sparsePatch K t P := by
  let C := {P : Set Space | ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ P = {y | H y = d}}
  have cover : S ⊆ ⋃ P ∈ C, sparsePatch K t P := by
    intro z hz
    obtain ⟨H,d,hn,on,thin⟩ := sp z hz
    have cp : IsClosed {y | H y = d} := isClosed_eq H.continuous_of_finiteDimensional continuous_const
    exact mem_biUnion (show {y | H y = d} ∈ C from ⟨H,d,hn,rfl⟩) (mem_sparsePatch cp on thin)
  obtain ⟨D,sub,fin,all⟩ := hc.elim_finite_subcover_image (fun P _ => sparsePatch_open K ct P) cover
  exact ⟨D,fin,fun _ hp => sub hp,all⟩

theorem compact_planes (hc : IsCompact S) (ct : Continuous t)
    (sp : ∀ z ∈ S, SparsePlane K (t z))
    (four : ∀ z ∈ S, ∀ (H : Space →ₗ[ℝ] ℝ) (d : ℝ),
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → H (K.curve (t z i)) ≠ d →
        H (K.curve (t z j)) ≠ d → H (K.curve (t z k)) = d) →
          ∀ i, H (K.curve (t z i)) = d) :
    ∃ D : Set (Set Space), D.Finite ∧
      (∀ P ∈ D, ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ P = {y | H y = d}) ∧
      ∀ z ∈ S, ∃ P ∈ D, (∀ i, K.curve (t z i) ∈ P) ∧ SparseSix K (t z) P := by
  obtain ⟨D,fin,planes,cover⟩ := compact_plane_patches hc ct sp
  refine ⟨D,fin,planes,?_⟩
  intro z hz
  obtain ⟨P,hp,good⟩ := mem_iUnion₂.mp (cover hz)
  obtain ⟨H,d,_,rfl⟩ := planes P hp
  have cp : IsClosed {y | H y = d} := isClosed_eq H.continuous_of_finiteDimensional continuous_const
  refine ⟨_,hp,four z hz H d ?_,sparsePatch_sparse cp good⟩
  intro i j k ij ik jk hi hj
  rcases good i j k ij ik jk with h|h|h
  · exact (hi (show t z i ∈ K.curve ⁻¹' {y | H y = d} from interior_subset h)).elim
  · exact (hj (show t z j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset h)).elim
  · exact (show t z k ∈ K.curve ⁻¹' {y | H y = d} from interior_subset h)

end
end Tame.Ray.Box
