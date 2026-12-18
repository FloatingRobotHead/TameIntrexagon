module
public import PlanarOpen
public import RegularPoint

/-!
# A patch of an embedded disk in an affine plane

A subspace of dimension at most two admits a linear injection into the
coordinate plane. Apply planar openness to this projection on a disk
patch. Its image contains a neighborhood, forcing dimension two.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter Module
noncomputable section

private theorem plane_image {z : StandardDisk} {U : Set StandardDisk}
    (h : U ∈ 𝓝 z) (hz : ‖z.val‖ < 1) {f : StandardDisk → ℝ × ℝ}
    (cf : Continuous f) (ij : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let j : StandardDisk → ℝ × ℝ := e ∘ Subtype.val
  have ej : IsEmbedding j := e.isEmbedding.comp IsEmbedding.subtypeVal
  have hu : j '' U ∈ 𝓝 (j z) := by
    rw [show j = e ∘ Subtype.val from rfl,image_comp]
    apply e.isOpenMap.image_mem_nhds
    have h' : Subtype.val '' U ∈ map Subtype.val (𝓝 z) :=
      mem_map.mpr (mem_of_superset h (subset_preimage_image _ _))
    have m : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z.val :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball] using hz)) Metric.ball_subset_closedBall
    rwa [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr m] at h'
  letI : Nonempty StandardDisk := ⟨z⟩
  let g := f ∘ invFun j
  have hj (y) : g (j y) = f y := congrArg f (leftInverse_invFun ej.injective y)
  have cg : ContinuousOn g (j '' U) := by
    apply ej.isInducing.continuousOn_image_iff.mpr
    rw [show g ∘ j = f from funext hj]
    exact cf.continuousOn
  have ig : InjOn g (j '' U) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ k
    rw [hj,hj] at k
    exact congrArg j (ij ha hb k)
  have op := plane_interior hu cg ig
  rwa [hj,← image_comp,show g ∘ j = f from funext hj] at op

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : StandardDisk → E} {p : AffineSubspace ℝ E}

private theorem plane_projection (hp : finrank ℝ p.direction ≤ 2) :
    ∃ g : E →ₗ[ℝ] (ℝ × ℝ), InjOn g p := by
  let W := Fin (2 - finrank ℝ p.direction) → ℝ
  have eq : finrank ℝ (p.direction × W) = finrank ℝ (ℝ × ℝ) := by
    simp only [finrank_prod,W,finrank_pi,Fintype.card_fin,finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (p.direction × W) (ℝ × ℝ) eq
  let f := e.toLinearMap.comp (LinearMap.inl ℝ p.direction W)
  have inj : Injective f := e.injective.comp LinearMap.inl_injective
  obtain ⟨g,he⟩ := f.exists_extend
  refine ⟨g,fun x hx y hy h => ?_⟩
  let v : p.direction := ⟨x - y,AffineSubspace.vsub_mem_direction hx hy⟩
  have z : f v = f 0 := by
    rw [← he,map_zero]
    change g (x-y) = 0
    rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (inj z))

theorem disk_in_plane (ed : IsEmbedding d) {z : StandardDisk} (hz : ‖z.val‖ < 1)
    (hp : finrank ℝ p.direction ≤ 2) (localP : ∀ᶠ w in 𝓝 z, d w ∈ p) :
    2 ≤ finrank ℝ p.direction ∧ range d ∈ 𝓝[(p : Set E)] (d z) := by
  obtain ⟨g,ig⟩ := plane_projection hp
  let U := d ⁻¹' (p : Set E)
  have u : U ∈ 𝓝 z := localP
  have mem : d z ∈ p := (show z ∈ U from mem_of_mem_nhds u)
  have cg := g.continuous_of_finiteDimensional
  have op := plane_image u hz (cg.comp ed.continuous)
    (fun a ha b hb e => ed.injective (ig ha hb e))
  constructor
  · let f := g.comp p.direction.subtype
    have sur : Surjective f := by
      intro v
      have c : Continuous (fun t : ℝ => g (d z) + t • v) := by fun_prop
      have near : ∀ᶠ t in 𝓝 (0:ℝ), g (d z) + t • v ∈ (g ∘ d) '' U :=
        c.continuousAt (by simpa only [Function.comp_apply,zero_smul,add_zero] using op)
      obtain ⟨t,ht,w,hw,eq⟩ := near.exists_gt
      let b : p.direction := ⟨d w - d z,AffineSubspace.vsub_mem_direction hw mem⟩
      refine ⟨t⁻¹ • b,?_⟩
      rw [map_smul]
      change t⁻¹ • g (d w - d z) = v
      rw [map_sub,show g (d w) = _ from eq,add_sub_cancel_left,inv_smul_smul₀ ht.ne']
    have fr := LinearMap.finrank_range_le f
    rw [LinearMap.range_eq_top.mpr sur] at fr
    simpa [finrank_prod] using fr
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨g ⁻¹' ((g ∘ d) '' U),cg.continuousAt.preimage_mem_nhds op,?_⟩
    rintro x ⟨⟨w,hw,e⟩,hx⟩
    exact ⟨w,ig hw hx e⟩

end
end WeakSakuma
end
