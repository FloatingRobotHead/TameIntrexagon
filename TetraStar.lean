module
public import SakumaIII

/-!
# Stars of triangles in the terminal triangulation

The possible fourth vertices are exactly the additional stars meeting
the common intersection of the three stars. Affine projection evaluates
a signed height as the barycentric average of the vertex heights.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def extra (x : H.B.X) : Set D.V :=
  {i | x ∉ D.star i ∧ ∃ y ∈ D.star i, ∀ j, x ∈ D.star j → y ∈ D.star j}

theorem in_star_iff (x : H.B.X) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  ⟨fun h => (show 0 < (D.e.symm x).val i from h).ne',
    fun h => lt_of_le_of_ne (D.K.nonneg _ (D.e.symm x).property i) (Ne.symm h)⟩

theorem extra_support {x : H.B.X} (card : {i | x ∈ D.star i}.ncard = 3)
    {i : D.V} (hi : i ∈ D.extra x) :
    ∃ y : ↥D.K.points, {j | y.val j ≠ 0}.ncard = 4 ∧
      ∀ j, y.val j ≠ 0 ↔ j = i ∨ x ∈ D.star j := by
  obtain ⟨missing,z,hz,sub⟩ := hi
  let y := D.e.symm z
  let S := insert i {j | x ∈ D.star j}
  have size : S.ncard = 4 := by
    rw [show S = insert i {j | x ∈ D.star j} from rfl,
      ncard_insert_of_notMem (show i ∉ {j | x ∈ D.star j} from missing),card]
  have inc : S ⊆ {j | y.val j ≠ 0} := by
    intro j e
    apply (D.in_star_iff z j).mp
    rcases e with rfl|h
    · exact hz
    exact sub _ h
  have eq := eq_of_subset_of_ncard_le inc ((D.dim y).trans_eq size.symm)
  exact ⟨y,eq ▸ size,fun j => (Set.ext_iff.mp eq j).symm⟩

theorem stars_near (x : H.B.X) :
    {y | ∀ i, x ∈ D.star i → y ∈ D.star i} ∈ 𝓝 x := by
  change ∀ᶠ y in 𝓝 x, ∀ i, x ∈ D.star i → y ∈ D.star i
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ D.star i
  · have g : ∀ᶠ y in 𝓝 x, y ∈ D.star i := (D.K.star_open D.e i).mem_nhds h
    exact g.mono (fun _ hy _ => hy)
  exact Eventually.of_forall (fun _ a => (h a).elim)

/-- Interior points project to ambient neighborhoods on any chosen neighborhood. -/
theorem projected_stars (cf : Continuous F) {x : H.B.X} (hx : x ∈ H.interiorSet) :
    (P.e ∘ H.r.q) '' {y | ∀ i, x ∈ D.star i → y ∈ D.star i} ∈ 𝓝 (P.e (H.r.q x)) := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  change (P.e ∘ H.r.q) '' _ ∈ 𝓝 ((P.e ∘ H.r.q) x)
  rw [eq]
  exact e.image_mem_nhds src (D.stars_near x)

theorem small_height {L : R3 →ₗ[ℝ] ℝ} (nz : L ≠ 0) {U : Set R3} (h : U ∈ 𝓝 (0 : R3))
    (r : ℝ) : ∃ z ∈ U, ∃ t : ℝ, 0 < t ∧ L z = t * r := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_iff_ne_zero.mpr nz r
  have c : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ U := c.continuousWithinAt (by simpa using h)
  obtain ⟨t,ht,p⟩ := (near.and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨_,ht,t,p,by rw [map_smul,hv,smul_eq_mul]⟩

variable {v : D.V → R3} {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {c : ℝ}

theorem projected_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) (y : H.B.X) :
    L (P.e (H.r.q y)) - c = ∑ i, (D.e.symm y).val i * (L (v i) - c) := by
  have eq := aff (D.e.symm y)
  rw [D.e.apply_symm_apply] at eq
  rw [eq,map_sum]
  simp only [map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    D.K.total _ (D.e.symm y).property,one_mul]

theorem triangle_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (flat : ∀ i, x ∈ D.star i → L (v i) = c) :
    L (P.e (H.r.q x)) = c := by
  apply sub_eq_zero.mp
  rw [D.projected_height aff L c x]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (D.e.symm x).val i = 0
  · rw [hi,zero_mul]
  rw [flat i ((D.in_star_iff x i).mpr hi),sub_self,mul_zero]

/-- Every sign of a transverse direction appears on a fourth vertex at
an interior point. The factor r chooses the orientation. -/
theorem extra_direction (cf : Continuous F) (hx : x ∈ H.interiorSet)
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (nz : L ≠ 0) (flat : ∀ i, x ∈ D.star i → L (v i) = c)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ i ∈ D.extra x, 0 < (L (v i) - c) * r := by
  let a := P.e (H.r.q x)
  let U := (P.e ∘ H.r.q) '' {y | ∀ i, x ∈ D.star i → y ∈ D.star i}
  have ca : Continuous (fun z : R3 => a + z) := continuous_const.add continuous_id
  have near : {z | a + z ∈ U} ∈ 𝓝 (0 : R3) :=
    ca.continuousAt (by simpa [U,a] using D.projected_stars cf hx)
  obtain ⟨z,⟨y,hy,eq⟩,t,ht,hz⟩ := small_height nz near r
  have pos : 0 < (L (P.e (H.r.q y)) - c) * r := by
    change P.e (H.r.q y) = P.e (H.r.q x) + z at eq
    rw [eq,map_add,D.triangle_height aff flat,add_sub_cancel_left,hz,mul_assoc]
    exact mul_pos ht (mul_self_pos.mpr hr)
  rw [D.projected_height aff L c y,Finset.sum_mul] at pos
  by_contra! nonpos
  apply pos.not_ge
  apply Finset.sum_nonpos
  intro i _
  rw [mul_assoc]
  by_cases h : y ∈ D.star i
  · by_cases hi : x ∈ D.star i
    · simp [flat i hi]
    exact mul_nonpos_of_nonneg_of_nonpos (D.K.nonneg _ (D.e.symm y).property i)
      (nonpos i ⟨hi,y,h,hy⟩)
  rw [D.in_star_iff] at h
  rw [not_not.mp h,zero_mul]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
