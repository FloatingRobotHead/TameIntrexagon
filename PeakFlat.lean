module
public import Pyramid
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Baire.Lemmas

/-!
# Planar covers under finite affine formulas on the pyramid

For a continuous injection, the formulas that occur on sets of nonempty
interior are invertible. Their closed agreement sets still cover the pyramid,
including its boundary, so their inverses give a finite selection there.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

theorem FlatCover.select_affine {X ι : Type} [Finite ι] {n : ℕ}
    {u v : X → R3} {S : Set X} (flat : FlatCover (u '' S) n)
    (A : ι → R3 →ᵃ[ℝ] R3) (sel : ∀ p, ∃ i, v p = A i (u p)) :
    FlatCover (v '' S) n := by
  obtain ⟨T,fin,dim,cover⟩ := flat
  let M (i : ι) (a : AffineSubspace ℝ R3) := a.map (A i)
  refine ⟨image2 M univ T,finite_univ.image2 M fin,?_,?_⟩
  · rintro _ ⟨i,_,a,ha,rfl⟩
    unfold M
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (dim a ha)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,ha,m⟩ := cover _ (mem_image_of_mem u hp)
  obtain ⟨i,e⟩ := sel p
  exact ⟨M i a,⟨i,mem_univ _,a,ha,rfl⟩,AffineSubspace.mem_map.mpr ⟨u p,m,e.symm⟩⟩

namespace Finite3
variable {f : Peak → R3}

theorem affine_formulas (h : Finite3 f) :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → R3 →ᵃ[ℝ] R3), ∀ p, ∃ i, f p = A i p.val := by
  obtain ⟨ι,fin,c,a,b,d,sel⟩ := h
  let x := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz := LinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y := (LinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (LinearMap.snd ℝ ℝ ℝ).comp yz
  exact ⟨ι,fin,fun i => AffineMap.const ℝ R3 (c i) + (x.smulRight (a i)).toAffineMap +
    (y.smulRight (b i)).toAffineMap + (z.smulRight (d i)).toAffineMap,sel⟩

theorem flat_image (h : Finite3 f) {S : Set Peak}
    (flat : FlatCover (Subtype.val '' S : Set R3) 2) : FlatCover (f '' S) 2 := by
  obtain ⟨ι,fin,A,sel⟩ := h.affine_formulas
  exact flat.select_affine A sel

private theorem pyramid_regular : closure (interior pyramid) = pyramid := by
  have cv : Convex ℝ pyramid := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    constructor
    · change ‖a • x.2 + b • y.2‖ ≤ a * x.1 + b * y.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a * x.1 + b * y.1 ≤ 1
    exact (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')).trans
      hab.le
  have ne : (interior pyramid).Nonempty := by
    let U : Set R3 := {p | ‖p.2‖ < p.1 ∧ p.1 < 1}
    have op : IsOpen U := (isOpen_lt continuous_snd.norm continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
    have sub : U ⊆ pyramid := fun _ h => ⟨h.1.le,h.2.le⟩
    exact ⟨(1/2,0),interior_maximal sub op (by norm_num [U])⟩
  have cl : IsClosed pyramid := (isClosed_le continuous_snd.norm continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)
  rw [cv.closure_interior_eq_closure_of_nonempty_interior ne,cl.closure_eq]

private theorem invertible_of_open {A : R3 →ᵃ[ℝ] R3} {T : Set R3}
    (inj : InjOn A T) (ne : (interior T).Nonempty) : Bijective A := by
  obtain ⟨x,hx⟩ := ne
  have lin : Injective A.linear := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have ct : Continuous (fun t : ℝ => t • v + x) :=
      (continuous_id.smul continuous_const).add continuous_const
    have ok : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v + x ∈ T :=
      ct.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
        (by simpa using mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨t,ht,h⟩ := (ok.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    have eq : A (t • v + x) = A x := by
      rw [← vadd_eq_add,A.map_vadd,map_smul,hv,smul_zero,zero_vadd]
    have z := add_right_cancel ((inj ht (interior_subset hx) eq).trans (zero_add x).symm)
    exact (smul_eq_zero.mp z).resolve_left (ne_of_gt h)
  exact A.linear_bijective_iff.mp ⟨lin,LinearMap.surjective_of_injective lin⟩

theorem affine_equivs (h : Finite3 f) (cf : Continuous f) (inj : Injective f) :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → R3 ≃ᵃ[ℝ] R3), ∀ p, ∃ i, f p = A i p.val := by
  obtain ⟨ι,fin,A,sel⟩ := h.affine_formulas
  let T (i : ι) : Set R3 := Subtype.val '' {p : Peak | f p = A i p.val}
  have cl (i : ι) : IsClosed (T i) := by
    have cp : IsClosed pyramid := pyramid_regular ▸ isClosed_closure
    exact cp.isClosedMap_subtype_val _ (isClosed_eq cf
      ((A i).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have one (i : ι) : InjOn (A i) (T i) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
    exact congrArg Subtype.val (inj (hp.trans (e.trans hq.symm)))
  let good := {i : ι // Bijective (A i)}
  let W := ⋃ i : good, T i.val
  have cw : IsClosed W := isClosed_iUnion_of_finite (fun i => cl i.val)
  have sub : pyramid ⊆ W := by
    let D := ⋂ i, (frontier (T i))ᶜ
    have den : Dense D := dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (cl i)))
    rw [← pyramid_regular]
    refine closure_minimal ((den.open_subset_closure_inter isOpen_interior).trans
      (closure_minimal ?_ cw)) cw
    rintro x ⟨hx,hd⟩
    let p : Peak := ⟨x,interior_subset hx⟩
    obtain ⟨i,eq⟩ := sel p
    have m : x ∈ T i := ⟨p,eq,rfl⟩
    have mi : x ∈ interior (T i) := by
      by_contra bad
      exact mem_iInter.mp hd i ⟨subset_closure m,bad⟩
    exact mem_iUnion.mpr ⟨⟨i,invertible_of_open (one i) ⟨x,mi⟩⟩,m⟩
  refine ⟨good,inferInstance,fun i => AffineEquiv.ofBijective i.property,?_⟩
  intro p
  obtain ⟨i,q,hq,eq⟩ := mem_iUnion.mp (sub p.property)
  have e : q = p := Subtype.ext eq
  subst q
  exact ⟨i,hq⟩

theorem flat_preimage (h : Finite3 f) (cf : Continuous f) (inj : Injective f)
    {S : Set Peak} (flat : FlatCover (f '' S) 2) :
    FlatCover (Subtype.val '' S : Set R3) 2 := by
  obtain ⟨ι,fin,A,sel⟩ := h.affine_equivs cf inj
  apply flat.select_affine (fun i => (A i).symm.toAffineMap)
  intro p
  obtain ⟨i,e⟩ := sel p
  exact ⟨i,by rw [e]; exact ((A i).symm_apply_apply _).symm⟩

end Finite3
end
end WeakSakuma
end
