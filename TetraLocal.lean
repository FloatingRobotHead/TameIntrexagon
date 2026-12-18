module
public import TetraStar
public import TetraLinear

/-!
# The projected half-neighborhood of a tetrahedron along a triangle

Lift the displacement in the projected space by the affine inverse of
the tetrahedron. Three coordinates are already positive. The sign of
the height controls the fourth, and its nonzero value distinguishes
the open side of the triangle.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def fillsSide (x : H.B.X) (L : R3 →ₗ[ℝ] ℝ) (i : D.V) (h : ℝ) : Prop :=
  h ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : R3), 0 ≤ L z * h →
    ∃ y ∈ H.L.incident H.B x, P.e (H.r.q y) = P.e (H.r.q x) + z ∧
      (L z ≠ 0 → y ∈ D.star i) ∧ (∀ j, y ∈ D.star j → j = i ∨ x ∈ D.star j)

variable {v : D.V → R3} {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {c : ℝ}

/-- Sufficiently small barycentric motions remain in the neighborhood
on which the terminal projection is injective. -/
theorem motion_incident (x : H.B.X) (B : R3 →ₗ[ℝ] (D.V → ℝ)) :
    ∀ᶠ z in 𝓝 (0 : R3), ∀ p : ↥D.K.points, p.val = (D.e.symm x).val + B z →
      D.e p ∈ H.L.incident H.B x := by
  have near : ∀ᶠ p in 𝓝 (D.e.symm x), D.e p ∈ H.L.incident H.B x :=
    D.e.continuous.continuousAt (by
      rw [D.e.apply_symm_apply]
      exact mem_interior_iff_mem_nhds.mp (H.L.incident_neighborhood H.last.full x))
  rw [IsInducing.subtypeVal.nhds_eq_comap,Filter.eventually_comap] at near
  have c : Continuous (fun z : R3 => (D.e.symm x).val + B z) :=
    continuous_const.add B.continuous_of_finiteDimensional
  have t := c.tendsto 0
  simp only [map_zero,add_zero] at t
  exact t.eventually near

theorem extra_fills (card : {i | x ∈ D.star i}.ncard = 3)
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (inj : ∀ y : ↥D.K.points, Set.InjOn (P.e ∘ H.r.q ∘ D.e)
      {p : ↥D.K.points | ∀ i, y.val i = 0 → p.val i = 0})
    (nz : L ≠ 0) (flat : ∀ i, x ∈ D.star i → L (v i) = c)
    {i : D.V} (hi : i ∈ D.extra x) : D.fillsSide x L i (L (v i) - c) := by
  obtain ⟨y,four,supp⟩ := D.extra_support card hi
  have mono : InjOn (Position.affine (K := D.K) v)
      {p : ↥D.K.points | ∀ i, y.val i = 0 → p.val i = 0} := by
    intro a ha b hb e
    exact inj y ha hb ((aff a).trans (e.trans (aff b).symm))
  obtain ⟨B,mass,lift,vanish⟩ := tetra_inverse D.K v y four mono
  have coef (z : R3) : L z = B z i * (L (v i) - c) := by
    have eq : L z = ∑ j, B z j * (L (v j) - c) := by
      have e := congrArg L (lift z)
      simp only [map_sum,map_smul,smul_eq_mul] at e
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,zero_mul,sub_zero]
      exact e.symm
    rw [eq]
    apply Fintype.sum_eq_single i
    intro j ne
    by_cases a : y.val j = 0
    · rw [vanish _ _ a,zero_mul]
    rw [flat j (((supp j).mp a).resolve_left ne),sub_self,mul_zero]
  have away : L (v i) - c ≠ 0 := by
    intro bad
    apply nz
    apply LinearMap.ext
    intro z
    change L z = 0
    rw [coef,bad,mul_zero]
  let p := fun z : R3 => (D.e.symm x).val + B z
  have off (z : R3) (j : D.V) (hj : y.val j = 0) : p z j = 0 := by
    have zero : (D.e.symm x).val j = 0 := by_contra fun a =>
      ((supp j).mpr (.inr ((D.in_star_iff x j).mpr a))) hj
    simp [p,zero,vanish z j hj]
  have active : ∀ᶠ z in 𝓝 (0 : R3), ∀ j, x ∈ D.star j → 0 < p z j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : x ∈ D.star j
    · have g : Continuous fun z => p z j := (continuous_apply j).comp
        (continuous_const.add B.continuous_of_finiteDimensional)
      have a : ∀ᶠ z in 𝓝 (0 : R3), 0 < p z j :=
        g.continuousAt (isOpen_Ioi.mem_nhds (by
          simpa [p] using (show 0 < (D.e.symm x).val j from hj)))
      exact a.mono (fun _ h _ => h)
    exact Eventually.of_forall (fun _ a => (hj a).elim)
  refine ⟨away,?_⟩
  filter_upwards [active,D.motion_incident x B] with z pos incident
  intro side
  have at_i : p z i = B z i := by
    have zero : (D.e.symm x).val i = 0 := by_contra fun a =>
      hi.1 ((D.in_star_iff x i).mpr a)
    simp [p,zero]
  have ge : 0 ≤ p z i := by
    rw [at_i]
    rw [coef,mul_assoc] at side
    by_contra! neg
    exact (mul_neg_of_neg_of_pos neg (mul_self_pos.mpr away)).not_ge side
  have hp : p z ∈ D.K.points := by
    refine D.K.face _ y.property _ ?_ ?_ (off z)
    · intro j
      by_cases hj : y.val j = 0
      · exact (off z j hj).ge
      rcases (supp j).mp hj with rfl|h
      · exact ge
      exact (pos j h).le
    simp only [p,Pi.add_apply,Finset.sum_add_distrib,D.K.total _ (D.e.symm x).property,
      mass,add_zero]
  let a : ↥D.K.points := ⟨p z,hp⟩
  refine ⟨D.e a,incident a rfl,?_,?_,?_⟩
  · have orig := aff (D.e.symm x)
    rw [D.e.apply_symm_apply] at orig
    rw [aff,orig]
    change ∑ j, p z j • v j = _
    simp only [p,Pi.add_apply,add_smul,Finset.sum_add_distrib,lift]
  · intro hn
    rw [D.in_star_iff,D.e.symm_apply_apply]
    change p z i ≠ 0
    rw [at_i]
    exact fun zero => hn (by rw [coef,zero,zero_mul])
  intro j hj
  rw [D.in_star_iff,D.e.symm_apply_apply] at hj
  exact (supp j).mp (mt (off z j) hj)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
