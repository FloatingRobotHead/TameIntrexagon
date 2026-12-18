module
public import FiniteCells

/-!
# Dimension bounds for unions of convex hulls in an affine arrangement

A small motion in a tangent direction stays in the same sign face.
A finite union of convex hulls covering that face therefore covers its
tangent space by finitely many direction spaces. At least one of those
spaces contains the entire tangent space, giving the rank bound.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

theorem point_marked_iff {M : Set E}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) :
    A.point u ∈ M ↔ ∀ i, u i ≠ 0 → A.center i ∈ M := by
  obtain ⟨i,hi,h,s⟩ := A.point_label hu
  constructor
  · intro p j hj
    exact sat _ p _ (by rw [h,A.center_label]; exact s j hj)
  exact fun c => sat _ (c i hi) _ (by rw [h,A.center_label])

theorem tangent_near {i : A.V} {v : E} (h : v ∈ A.tangent i) :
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
        unfold f AffineTest.eval
        rw [map_add,map_smul,A.mem_tangent.mp h j e,smul_zero,add_zero]
        exact e
      exact ⟨fun _ => z.ge,fun _ => z.le⟩
    have near : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f j t :=
      (c j).continuousWithinAt (isOpen_Ioi.mem_nhds (by simpa [f] using p))
    exact near.mono fun _ ht => ⟨fun _ => ht.le,fun a => (p.not_ge a).elim⟩
  exact good.mono fun _ hg => A.sub_iff.mpr ⟨fun j => (hg j).1,fun j => (hg j).2⟩

omit [FiniteDimensional ℝ E] in
private theorem dense_compl (W : Submodule ℝ E) (N : Submodule ℝ W) (h : N ≠ ⊤) :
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

private theorem finite_cover {ι : Type} [Finite ι] (W : Submodule ℝ E)
    (L : ι → Submodule ℝ E) (h : ∀ v ∈ W, ∃ i, v ∈ L i) : ∃ i, W ≤ L i := by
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

omit [FiniteDimensional ℝ E] in
private theorem hull_near (x v : E) {s : Set E} (fin : s.Finite) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ convexHull ℝ s → x ∈ convexHull ℝ s := by
  by_cases hx : x ∈ convexHull ℝ s
  · exact Eventually.of_forall fun _ _ => hx
  have c : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∉ convexHull ℝ s :=
    c.continuousWithinAt ((fin.isClosed_convexHull (𝕜 := ℝ)).isOpen_compl.mem_nhds (by simpa using hx))
  exact near.mono fun _ ht e => (ht e).elim

omit [FiniteDimensional ℝ E] in
private theorem vector_rank {s : Set E} (fin : s.Finite) (ne : s.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ s) + 1 ≤ s.ncard := by
  obtain ⟨x,hx⟩ := ne
  let f := fun y : E => y -ᵥ x
  let T := f '' (s \ {x})
  have ft : T.Finite := fin.diff.image f
  letI := ft.fintype
  rw [vectorSpan_eq_span_vsub_set_right_ne ℝ hx,← Set.ncard_diff_singleton_add_one hx fin]
  apply Nat.add_le_add_right
  have h : Module.finrank ℝ (Submodule.span ℝ T) ≤ T.ncard := by
    rw [Set.ncard_eq_toFinset_card T ft]
    exact finrank_span_le_card _
  exact h.trans (Set.ncard_image_le fin.diff)

theorem cover_rank {M : Set E} {k : ℕ}
    (poly : ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
      M = ⋃ s ∈ S, convexHull ℝ s)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {i : A.V} (hi : A.center i ∈ M) : A.rank i < k := by
  obtain ⟨S,fin,bound,rfl⟩ := poly
  letI := fin.fintype
  let I := {s : S // A.center i ∈ convexHull ℝ s.val}
  let L (j : I) := vectorSpan ℝ j.val.val
  have cover (v : E) (hv : v ∈ A.tangent i) : ∃ j, v ∈ L j := by
    have good := eventually_all.mpr fun s : S => hull_near (A.center i) v (bound _ s.property).1
    obtain ⟨t,ht,g,p⟩ := ((A.tangent_near hv).and (good.and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
    obtain ⟨s,hs,mem⟩ := mem_iUnion₂.mp (sat _ hi _ ht)
    have m := g ⟨s,hs⟩ mem
    refine ⟨⟨⟨s,hs⟩,m⟩,((vectorSpan ℝ s).smul_mem_iff p.ne').mp ?_⟩
    have d := AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan s mem) (convexHull_subset_affineSpan s m)
    rw [direction_affineSpan,vsub_eq_sub,add_sub_cancel_left] at d
    exact d
  obtain ⟨j,hj⟩ := finite_cover _ L cover
  obtain ⟨fs,le⟩ := bound _ j.val.property
  have ne := convexHull_nonempty_iff.mp ⟨_,j.property⟩
  exact (Nat.add_le_add_right (Submodule.finrank_mono hj) 1).trans ((vector_rank fs ne).trans le)

theorem cover_dim {M : Set E} {k : ℕ}
    (poly : ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
      M = ⋃ s ∈ S, convexHull ℝ s)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k := by
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (hi : u i ≠ 0) : A.rank i ∈ (↑(Finset.range k) : Set ℕ) :=
    Finset.mem_range.mpr (A.cover_rank poly sat ((A.point_marked_iff sat hu).mp p i hi))
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans_eq (by rw [Set.ncard_coe_finset,Finset.card_range])

end
end WeakSakuma.FiniteCells
end
