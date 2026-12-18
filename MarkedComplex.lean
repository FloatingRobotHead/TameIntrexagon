module
public import MarkedExterior
public import ArrInj
public import ArrDim

/-!
# Saturated polygons give full one-dimensional subcomplexes

Every sufficiently short motion tangent to a sign face stays in the
same marked set. At a point of a polygon only finitely many directions
occur. A vector space covered by finitely many lines has dimension at
most one. This bounds each chain of marked faces by two vertices.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Function Topology Filter
noncomputable section

variable {J : Type} [Fintype J] (A : Arrangement J)

theorem point_marked_iff {M : Set R3}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) :
    A.point u ∈ M ↔ ∀ i, u i ≠ 0 → A.center i ∈ M := by
  obtain ⟨i,hi,h,s⟩ := A.point_label hu
  constructor
  · intro p j hj
    exact sat _ p _ (by rw [h,A.center_label]; exact s j hj)
  exact fun c => sat _ (c i hi) _ (by rw [h,A.center_label])

theorem tangent_near {i : A.V} {v : R3} (h : v ∈ A.tangent i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.label (A.center i) ⊆ A.label (A.center i + t • v) := by
  let f (j : J) (t : ℝ) := (A.test j).eval (A.center i + t • v)
  have c (j) : Continuous (f j) :=
    (A.test j).eval_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j,
      (0 ≤ (A.test j).eval (A.center i) → 0 ≤ f j t) ∧
      ((A.test j).eval (A.center i) ≤ 0 → f j t ≤ 0) := by
    apply eventually_all.mpr
    intro j
    rcases lt_trichotomy ((A.test j).eval (A.center i)) 0 with n|e|p
    · have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f j t < 0 :=
        (c j).continuousWithinAt (isOpen_Iio.mem_nhds (by simpa [f] using n))
      exact near.mono fun _ ht => ⟨fun a => (n.not_ge a).elim,fun _ => ht.le⟩
    · apply Eventually.of_forall
      intro t
      have z : f j t = 0 := by
        unfold f PlaneTest.eval
        rw [map_add,map_smul,A.mem_tangent.mp h j e,smul_zero,add_zero]
        exact e
      exact ⟨fun _ => z.ge,fun _ => z.le⟩
    have near : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f j t :=
      (c j).continuousWithinAt (isOpen_Ioi.mem_nhds (by simpa [f] using p))
    exact near.mono fun _ ht => ⟨fun _ => ht.le,fun a => (p.not_ge a).elim⟩
  exact good.mono fun _ hg => A.sub_iff.mpr ⟨fun j => (hg j).1,fun j => (hg j).2⟩

private theorem dense_compl (W : Submodule ℝ R3) (N : Submodule ℝ W) (h : N ≠ ⊤) :
    Dense (↑N : Set W)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨x,hx⟩
  by_cases hxN : x ∈ N
  · obtain ⟨y,hy⟩ : ∃ y, y ∉ N := by
      by_contra! all
      exact h (top_unique (fun z _ => all z))
    have c : Continuous (fun t : ℝ => x + t • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have near : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • y ∈ U :=
      c.continuousWithinAt (op.mem_nhds (by simpa using hx))
    obtain ⟨t,ht,p⟩ := (near.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
    exact ⟨_,ht,fun a => hy ((N.smul_mem_iff p.ne').mp ((N.add_mem_iff_right hxN).mp a))⟩
  exact ⟨x,hx,hxN⟩

private theorem finite_cover {ι : Type} [Finite ι] (W : Submodule ℝ R3)
    (L : ι → Submodule ℝ R3) (h : ∀ v ∈ W, ∃ i, v ∈ L i) : ∃ i, W ≤ L i := by
  by_contra! bad
  let N (i : ι) := (L i).comap W.subtype
  have proper (i) : N i ≠ ⊤ := by
    intro e
    apply bad i
    intro x hx
    change (⟨x,hx⟩ : W) ∈ N i
    rw [e]
    exact Submodule.mem_top
  have all (S : Set ι) (hs : S.Finite) : Dense (⋂ i ∈ S, (↑(N i) : Set W)ᶜ) := by
    induction S,hs using Set.Finite.induction_on with
    | empty => rw [biInter_empty]; exact dense_univ
    | @insert i S _ _ ih =>
      rw [biInter_insert]
      exact (dense_compl W (N i) (proper i)).inter_of_isOpen_left ih
        (N i).closed_of_finiteDimensional.isOpen_compl
  obtain ⟨v,hv⟩ := (all univ finite_univ).nonempty
  obtain ⟨i,hi⟩ := h _ v.property
  exact mem_iInter₂.mp hv i (mem_univ _) hi

private theorem segment_near (x v a b : R3) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ segment ℝ a b → x ∈ segment ℝ a b := by
  by_cases hx : x ∈ segment ℝ a b
  · exact Eventually.of_forall fun _ _ => hx
  have c : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have closed : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∉ segment ℝ a b :=
    c.continuousWithinAt (closed.isOpen_compl.mem_nhds (by simpa using hx))
  exact near.mono fun _ ht e => (ht e).elim

theorem marked_rank {M : Set R3} (poly : Polygonal M)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {i : A.V} (hi : A.center i ∈ M) : A.rank i ≤ 1 := by
  obtain ⟨ι,fin,a,b,rfl⟩ := poly
  let L j := Submodule.span ℝ ({b j - a j} : Set R3)
  have cover (v : R3) (hv : v ∈ A.tangent i) : ∃ j, v ∈ L j := by
    have good := eventually_all.mpr fun j => segment_near (A.center i) v (a j) (b j)
    obtain ⟨t,ht,g,p⟩ := ((A.tangent_near hv).and (good.and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
    obtain ⟨j,mem⟩ := mem_iUnion.mp (sat _ hi _ ht)
    have m := g j mem
    rw [segment_eq_image'] at mem m
    obtain ⟨s,_,hs⟩ := mem
    obtain ⟨r,_,hr⟩ := m
    refine ⟨j,((L j).smul_mem_iff p.ne').mp ?_⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨s-r,?_⟩
    rw [sub_smul]
    change a j + s • (b j - a j) = _ at hs
    change a j + r • (b j - a j) = _ at hr
    rw [← add_sub_add_left_eq_sub _ _ (a j),hs,hr,add_sub_cancel_left]
  obtain ⟨j,hj⟩ := finite_cover _ L cover
  exact (Submodule.finrank_mono hj).trans (by
    simpa using finrank_span_le_card (R := ℝ) ({b j - a j} : Set R3))

theorem marked_dim {M : Set R3} (poly : Polygonal M)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 2 := by
  have le (i) (hi : u i ≠ 0) := A.marked_rank poly sat ((A.point_marked_iff sat hu).mp p i hi)
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (hi : u i ≠ 0) : A.rank i ∈ ({0,1} : Set ℕ) := by
    have h := le i hi
    simp only [mem_insert_iff,mem_singleton_iff]
    omega
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans (by simp)

end
end WeakSakuma.Arrangement
end
