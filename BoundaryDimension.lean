module
public import CellDimension

/-!
# Dimension bound for marked faces in a projected boundary

Near its chosen center every face contains a relatively open piece of its
tangent plane translated to the center. A locally injective projection is
injective on that plane. At a boundary point the projected plane cannot
fill three-space, since its image would contain a neighborhood of the point.
-/

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

/-- The relative neighborhood in the tangent space is uniform in direction. -/
theorem tangent_nhds (i : A.V) {U : Set E} (hU : U ∈ 𝓝 (A.center i)) :
    {v : A.tangent i | A.center i + v.val ∈ U ∩ A.region} ∈ 𝓝 (0 : A.tangent i) := by
  let f := fun v : A.tangent i => A.center i + v.val
  have cf : Continuous f := continuous_const.add continuous_subtype_val
  have cu : ∀ᶠ v in 𝓝 (0 : A.tangent i), f v ∈ U :=
    cf.continuousAt (by simpa [f] using hU)
  have signs : ∀ᶠ v in 𝓝 (0 : A.tangent i), ∀ j : J,
      (0 ≤ (A.test j).eval (A.center i) → 0 ≤ (A.test j).eval (f v)) ∧
      ((A.test j).eval (A.center i) ≤ 0 → (A.test j).eval (f v) ≤ 0) := by
    apply eventually_all.mpr
    intro j
    have c := (A.test j).eval_cont.comp cf
    rcases lt_trichotomy ((A.test j).eval (A.center i)) 0 with neg|zero|pos
    · have near : ∀ᶠ v in 𝓝 (0 : A.tangent i), (A.test j).eval (f v) < 0 :=
        c.continuousAt (isOpen_Iio.mem_nhds (by simpa [f] using neg))
      exact near.mono fun _ n => ⟨fun h => (neg.not_ge h).elim,fun _ => n.le⟩
    · apply Eventually.of_forall
      intro v
      have e : (A.test j).eval (f v) = 0 := by
        unfold f AffineTest.eval
        rw [map_add,A.mem_tangent.mp v.property j zero,add_zero]
        exact zero
      exact ⟨fun _ => e.ge,fun _ => e.le⟩
    have near : ∀ᶠ v in 𝓝 (0 : A.tangent i), 0 < (A.test j).eval (f v) :=
      c.continuousAt (isOpen_Ioi.mem_nhds (by simpa [f] using pos))
    exact near.mono fun _ p => ⟨fun _ => p.le,fun h => (pos.not_ge h).elim⟩
  exact (cu.and signs).mono fun v h => ⟨h.1,A.saturated _ (A.center_mem i) (f v)
    (fun j => (h.2 j).1) (fun j => (h.2 j).2)⟩

/-- Linear injectivity on a tangent follows from local injectivity on the region. -/
theorem tangent_inj (i : A.V) (L : E →ₗ[ℝ] R3)
    (loc : ∃ U ∈ 𝓝 (A.center i), InjOn L (U ∩ A.region)) :
    Injective (L.domRestrict (A.tangent i)) := by
  obtain ⟨U,hU,inj⟩ := loc
  have near (v : A.tangent i) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      A.center i + t • v.val ∈ U ∩ A.region := by
    have c : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
    have h := A.tangent_nhds i hU
    exact c.continuousWithinAt (x := 0) (s := Ioi 0) (by simpa using h)
  intro x y e
  obtain ⟨t,ht,hx,hy⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((near x).and (near y))).exists
  have eq : L x.val = L y.val := e
  have same := inj hx hy (by rw [map_add,map_add,map_smul,map_smul,eq])
  exact Subtype.ext (smul_right_injective E ht.ne' (add_left_cancel same))

theorem boundary_rank (i : A.V) (L : E →ₗ[ℝ] R3)
    (loc : ∃ U ∈ 𝓝 (A.center i), InjOn L (U ∩ A.region))
    (bd : ∃ W ∈ 𝓝 (A.center i), L (A.center i) ∉ interior (L '' (W ∩ A.region))) :
    A.rank i < 3 := by
  let T := L.domRestrict (A.tangent i)
  have proper : LinearMap.range T < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have op := (isOpenMap_add_left (L (A.center i))).comp
      (T.isOpenMap_of_finiteDimensional (LinearMap.range_eq_top.mp eq))
    obtain ⟨W,hW,missing⟩ := bd
    apply missing
    apply mem_interior_iff_mem_nhds.mpr
    have im := op.image_mem_nhds (A.tangent_nhds i hW)
    simp only [Function.comp_apply,map_zero,add_zero] at im
    apply mem_of_superset im
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨A.center i + v.val,hv,map_add L _ _⟩
  have lt := Submodule.finrank_lt_finrank_of_lt proper
  have d : Module.finrank ℝ R3 = 3 := by norm_num [R3]
  have inj : Injective T := A.tangent_inj i L loc
  rw [LinearMap.finrank_range_of_inj inj,finrank_top,d] at lt
  exact lt

/-- A chain of marked faces in the projected boundary has at most three terms. -/
theorem boundary_dim {M : Set E}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    (sub : M ⊆ A.region) (L : E →ₗ[ℝ] R3)
    (loc : ∀ x ∈ A.region, ∃ U ∈ 𝓝 x, InjOn L (U ∩ A.region))
    (bd : ∀ x ∈ M, ∃ W ∈ 𝓝 x, L x ∉ interior (L '' (W ∩ A.region)))
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 3 := by
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have bound (i) (hi : u i ≠ 0) : A.rank i ∈ (↑(Finset.range 3) : Set ℕ) := by
    have marked := (A.point_marked_iff sat hu).mp p i hi
    exact Finset.mem_range.mpr (A.boundary_rank i L (loc _ (sub marked)) (bd _ marked))
  exact (Set.ncard_le_ncard_of_injOn A.rank bound inj).trans_eq
    (by rw [Set.ncard_coe_finset,Finset.card_range])

end
end WeakSakuma.FiniteCells
end
