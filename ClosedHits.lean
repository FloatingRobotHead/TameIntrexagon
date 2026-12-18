module

public import SquarePin

@[expose] public section

/-! The levels attained by raw solutions in a closed set of frames
form a compact set. Setting both weights and levels to zero drops the
two level equations while retaining all the other raw conditions. -/
namespace Tame.Ray.Box
open Set Split
noncomputable section
variable {K : Knot} {τ w ρ σ c δ p μ : ℝ} {κ : Time}
  {hw : 0 < w} {hs : w < 1/2} {E : Errors τ} {C : Bool → FrameBase τ → ℝ}

/-- The graph is compact even before bounding the target levels. -/
theorem raw_graph_compact (ht : 0 < τ) (hc : 0 < c)
    (ce : ∀ i, Continuous (E i).uncurry) (cc : ∀ i, Continuous (C i)) :
    IsCompact {a : PairLevel × TestPoint τ | a.2 ∈ RawTest K hw hs ρ σ c δ p μ κ E C a.1} := by
  let R := RawTest K hw hs ρ σ c δ p μ κ E (fun _ _ => 0) (fun _ => 0)
  have cr : IsCompact R := raw_compact K ht hw hs ρ σ hc δ p μ κ E ce
    (fun _ _ => 0) (fun _ => continuous_const) (fun _ => 0)
  let g (z : TestPoint τ) : PairLevel := fun i => growth K hw hs z.1 i * C i z.1
  have cg : Continuous g := continuous_pi fun i =>
    ((growth_continuous K hw hs i).mul (cc i)).comp continuous_fst
  have eq : {a : PairLevel × TestPoint τ | a.2 ∈ RawTest K hw hs ρ σ c δ p μ κ E C a.1} =
      (fun z => (g z,z)) '' R := by
    ext a
    constructor
    · intro ha
      exact ⟨a.2,⟨fun _ => mul_zero _,ha.2⟩,Prod.ext (funext ha.1) rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨fun _ => rfl,hz.2⟩
  rw [eq]
  exact cr.image (cg.prodMk continuous_id)

theorem raw_hits_compact (ht : 0 < τ) (hc : 0 < c)
    (ce : ∀ i, Continuous (E i).uncurry) (cc : ∀ i, Continuous (C i))
    {D : Set (FrameBase τ)} (hd : IsClosed D) :
    IsCompact {l : PairLevel | ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C l, z.1 ∈ D} := by
  let G := {a : PairLevel × TestPoint τ | a.2 ∈ RawTest K hw hs ρ σ c δ p μ κ E C a.1}
  have cg : IsCompact G := raw_graph_compact ht hc ce cc
  have eq : {l : PairLevel | ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C l, z.1 ∈ D} =
      Prod.fst '' (G ∩ (fun a => a.2.1) ⁻¹' D) := by
    ext l
    constructor
    · rintro ⟨z,hz,hdz⟩
      exact ⟨(l,z),⟨hz,hdz⟩,rfl⟩
    rintro ⟨a,⟨ha,hda⟩,rfl⟩
    exact ⟨a.2,ha,hda⟩
  rw [eq]
  exact (cg.inter_right (hd.preimage continuous_snd.fst)).image continuous_fst

theorem raw_vertices_compact (ht : 0 < τ) (hc : 0 < c)
    (ce : ∀ i, Continuous (E i).uncurry) (cc : ∀ i, Continuous (C i)) (l : PairLevel) :
    IsCompact (vertices K w '' (Prod.fst '' RawTest K hw hs ρ σ c δ p μ κ E C l)) :=
  ((raw_compact K ht hw hs ρ σ hc δ p μ κ E ce C cc l).image continuous_fst).image
    (vertices_continuous K w)

theorem raw_vertices_image {lo hi : ℝ} (ht : 0 < τ) (hc : 0 < c)
    (ce : ∀ i, Continuous (E i).uncurry) (cc : ∀ i, Continuous (C i)) :
    IsCompact {v : Fin 4 → Space | ∃ l ∈ levelsIn lo hi,
      ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C l, vertices K w z.1 = v} := by
  let G := {a : PairLevel × TestPoint τ | a.2 ∈ RawTest K hw hs ρ σ c δ p μ κ E C a.1}
  have cg : IsCompact G := raw_graph_compact ht hc ce cc
  have cl : IsClosed (levelsIn lo hi) := by
    unfold levelsIn
    rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  let f (a : PairLevel × TestPoint τ) := vertices K w a.2.1
  have eq : {v : Fin 4 → Space | ∃ l ∈ levelsIn lo hi,
      ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C l, vertices K w z.1 = v} =
      f '' (G ∩ Prod.fst ⁻¹' levelsIn lo hi) := by
    ext v
    constructor
    · rintro ⟨l,hl,z,hz,e⟩
      exact ⟨(l,z),⟨hz,hl⟩,e⟩
    rintro ⟨a,⟨ha,hl⟩,e⟩
    exact ⟨a.1,hl,a.2,ha,e⟩
  rw [eq]
  exact (cg.inter_right (cl.preimage continuous_fst)).image
    ((vertices_continuous K w).comp continuous_snd.fst)

theorem raw_hits_closed (ht : 0 < τ) (hc : 0 < c)
    (ce : ∀ i, Continuous (E i).uncurry) (cc : ∀ i, Continuous (C i))
    {P : Set Space} (hp : P ∈ Support.planes K) :
    IsClosed {l : PairLevel | ∃ z ∈ RawTest K hw hs ρ σ c δ p μ κ E C l,
      Carries K w z.1 P} := by
  have hd : IsClosed {x : FrameBase τ | Carries K w x P} := by
    unfold Carries
    rw [setOf_forall]
    exact isClosed_iInter fun i =>
      (listed_closed hp).preimage ((continuous_apply i).comp (vertices_continuous K w))
  exact (raw_hits_compact (K := K) (hw := hw) (hs := hs) (ρ := ρ) (σ := σ)
    (δ := δ) (p := p) (μ := μ) (κ := κ) ht hc ce cc hd).isClosed

/-- Include the prescribed tests in a countable family dense in the box. -/
theorem levels_dense_seq {lo hi : ℝ} (L : ℕ → PairLevel)
    (hL : ∀ n, L n ∈ levelsIn lo hi) :
    ∃ T : ℕ → PairLevel, (∀ n, T n ∈ levelsIn lo hi) ∧
      levelsIn lo hi ⊆ closure (range T) ∧ ∀ n, ∃ m, T m = L n := by
  let Q := levelsIn lo hi
  letI : Nonempty Q := ⟨⟨L 0,hL 0⟩⟩
  let d := TopologicalSpace.denseSeq Q
  let A := (Subtype.val : Q → PairLevel) '' range d
  have cA : A.Countable := (countable_range d).image _
  obtain ⟨T,hT⟩ := (cA.union (countable_range L)).exists_eq_range
    ⟨L 0,Or.inr (mem_range_self 0)⟩
  refine ⟨T,?_,?_,?_⟩
  · intro n
    have hn : T n ∈ A ∪ range L := hT.symm ▸ mem_range_self n
    rcases hn with ⟨q,_,eq⟩|⟨k,eq⟩
    · exact eq ▸ q.property
    exact eq ▸ hL k
  · rw [← hT]
    refine Subset.trans ?_ (closure_mono (subset_union_left (s := A)))
    intro l hl
    exact image_closure_subset_closure_image (s := range d) continuous_subtype_val
      ⟨⟨l,hl⟩,TopologicalSpace.denseRange_denseSeq Q ⟨l,hl⟩,rfl⟩
  intro n
  change L n ∈ range T
  rw [← hT]
  exact Or.inr (mem_range_self n)

end
end Tame.Ray.Box
