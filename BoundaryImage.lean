module
public import MarkedTower

/-!
# Detecting boundary points in the projected terminal complex

The coordinates of the terminal complex project linearly into the exterior.
Near any point, restricting to the pieces through that point gives an
injective projection. If their images contain an ambient neighborhood of the
projected point, the incident pieces give a chart and the point is interior.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Tower Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem interior_of_incident (cf : Continuous F) (x : H.B.X)
    (hx : P.e (H.r.q x) ∈ interior (P.e '' H.L.localTarget H.B x)) :
    x ∈ H.interiorSet := by
  have hc : H.r.q x ∈ interior (P.e ⁻¹' (P.e '' H.L.localTarget H.B x)) :=
    preimage_interior_subset_interior_preimage P.emb.continuous hx
  rw [preimage_image_eq _ P.emb.injective] at hc
  refine ⟨?_,H.L.chart_strict H.last.full H.last.tracks H.r x hc⟩
  change P.e (H.r.q x) ∈ inside F R
  rw [← interior_exterior cf,← P.image]
  exact interior_mono (image_subset_range _ _) hx

theorem incident_coord_nhds (x : H.B.X) :
    ∃ W ∈ 𝓝 (H.L.coordinates H.r x), ∀ y, H.L.coordinates H.r y ∈ W →
      y ∈ H.L.incident H.B x := by
  have emb := H.L.coordinates_embedding H.last.full H.last.tracks H.r (by norm_num) P.dim
  obtain ⟨W,op,e⟩ := emb.isEmbedding.isInducing.isOpen_iff.mp
    (isOpen_interior (s := H.L.incident H.B x))
  have mem (y) : H.L.coordinates H.r y ∈ W ↔ y ∈ interior (H.L.incident H.B x) :=
    Set.ext_iff.mp e y
  exact ⟨W,op.mem_nhds ((mem x).mpr (H.L.incident_neighborhood H.last.full x)),
    fun y hy => interior_subset ((mem y).mp hy)⟩

theorem projection_tests (cf : Continuous F) (ad : P.Adapted m) :
    ∃ L : ((P.V → ℝ) × (Fin H.n → ℝ)) →ₗ[ℝ] R3,
      (∀ x, L (H.L.coordinates H.r x) = P.e (H.r.q x)) ∧
      (∀ x ∈ range (H.L.coordinates H.r), ∃ U ∈ 𝓝 x,
        InjOn L (U ∩ range (H.L.coordinates H.r))) ∧
      (∀ x ∈ H.L.coordinates H.r '' H.interiorSetᶜ, ∃ W ∈ 𝓝 x,
        L x ∉ interior (L '' (W ∩ range (H.L.coordinates H.r)))) := by
  obtain ⟨v,hv⟩ := ad.affine
  let L : ((P.V → ℝ) × (Fin H.n → ℝ)) →ₗ[ℝ] R3 := {
    toFun := fun y => ∑ i, y.1 i • v i
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
        Finset.smul_sum,smul_smul] }
  have proj (x : H.B.X) : L (H.L.coordinates H.r x) = P.e (H.r.q x) :=
    (hv _).symm
  refine ⟨L,proj,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨W,nh,sub⟩ := H.incident_coord_nhds x
    refine ⟨W,nh,?_⟩
    rintro _ ⟨hy,y,rfl⟩ _ ⟨hz,z,rfl⟩ eq
    rw [proj,proj] at eq
    exact congrArg (H.L.coordinates H.r) (H.L.inj_incident H.last.tracks H.r x
      (sub y hy) (sub z hz) (P.emb.injective eq))
  rintro _ ⟨x,bx,rfl⟩
  obtain ⟨W,nh,sub⟩ := H.incident_coord_nhds x
  refine ⟨W,nh,fun hi => bx (H.interior_of_incident cf x ?_)⟩
  rw [proj] at hi
  apply interior_mono _ hi
  rintro _ ⟨_,⟨hy,y,rfl⟩,rfl⟩
  refine ⟨H.r.q y,?_,(proj y).symm⟩
  rw [← H.L.incident_target H.r x]
  exact ⟨y,sub y hy,rfl⟩

end
end WeakSakuma.Presentation.Rise
end
