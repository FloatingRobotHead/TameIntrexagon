module
public import VertexLink
public import VertexEuler

/-!
# The rim of a boundary vertex link

Each point in the opposite complex lies under a tetrahedron through
the vertex. On the boundary the same argument uses an induced triangle.
The edges obtained by deleting the vertex from those triangles are
exactly the odd-incidence edges of the link.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

private theorem drop_face (v : D.V) (k : ℕ) (t : Overlap D.star (k+1)) (ht : v ∈ t.val) :
    ∃ s : Overlap (LinkLower.cover (linkFamily D.star v)) k,
      ∀ i : D.Neighbor v, i ∈ s.val ↔ i.val.val ∈ t.val := by
  let r := Overlap.dropVertex D.star v (k := k) ⟨t,ht⟩
  obtain ⟨s,eq⟩ := (LinkLower.forget _ k).surjective r
  refine ⟨s,fun i => ?_⟩
  have mem : i.val ∈ (LinkLower.forget _ k s).val ↔ i ∈ s.val :=
    Finset.mem_map' (Embedding.subtype (fun j => (linkFamily D.star v j).Nonempty))
  rw [← mem,eq]
  exact Finset.mem_subtype

private theorem link_ne (v : D.V) (x : ↥(D.opposite v)) : (D.linkMark v x).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e x.val
  obtain ⟨j,rfl⟩ := D.neighbor_of_mem v hi
  exact ⟨j,hi⟩

private theorem link_face (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) (x : ↥(D.opposite v)) :
    ∃ t : Overlap (LinkLower.cover (linkFamily D.star v)) 3,
      D.linkMark v x ⊆ (↑t.val : Set (D.Neighbor v)) := by
  obtain ⟨y,hy,s⟩ := x.property.1
  obtain ⟨z,hz,size⟩ := D.pure cf ad charts y
  let a := Finset.univ.filter fun i => z ∈ D.star i
  have eq : (↑a : Set D.V) = {i | z ∈ D.star i} := by ext; simp [a]
  have card : a.card = 4 := by rw [← Set.ncard_coe_finset,eq,size]
  let t : Overlap D.star 4 := ⟨a,card,z,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have ht : v ∈ t.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz v hy⟩
  obtain ⟨r,hr⟩ := D.drop_face v 3 t ht
  exact ⟨r,fun i hi => (hr i).mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz _ (s _ hi)⟩)⟩

private theorem link_edge (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (x : ↥(D.opposite v)) (hx : x.val ∈ H.interiorSetᶜ) :
    ∃ t : Overlap (LinkLower.cover (linkFamily D.star v)) 2,
      D.linkMark v x ⊆ (↑t.val : Set (D.Neighbor v)) ∧ ∀ i ∈ t.val, i.val.val ∈ W := by
  obtain ⟨y,hy,s⟩ := x.property.1
  let a := insert v (Finset.univ.filter fun i => x.val ∈ D.star i)
  have keep (i : D.V) : i ∈ a ↔ i = v ∨ x.val ∈ D.star i := by simp [a]
  have pos : 0 < a.card := Finset.card_pos.mpr ⟨v,(keep _).mpr (.inl rfl)⟩
  let t : Overlap D.star a.card := ⟨a,rfl,y,by
    intro i hi
    rcases (keep _).mp hi with rfl|h
    · exact hy
    exact s _ h⟩
  have inc : (↑t.val : Set D.V) ⊆ W := by
    intro i hi
    rcases (keep i).mp hi with rfl|h
    · exact hv
    exact (bd _).mp (by rwa [D.e.apply_symm_apply]) i ((D.in_star_iff _ _).mp h)
  obtain ⟨b,hb⟩ := (include_range D.star W t).mpr inc
  obtain ⟨c,hc⟩ := D.boundary_cofaces charts bd pos b
  let u := includeFace D.star W c
  have incl : a ⊆ u.val := by
    have h := (include_subset D.star W b c).mpr hc
    rw [hb] at h
    exact h
  have sub : (↑u.val : Set D.V) ⊆ W := (include_range D.star W _).mp (mem_range_self c)
  obtain ⟨r,hr⟩ := D.drop_face v 2 u (incl ((keep _).mpr (.inl rfl)))
  exact ⟨r,fun i hi => (hr i).mpr (incl ((keep _).mpr (.inr hi))),
    fun i hi => sub ((hr i).mp hi)⟩

theorem vertex_rim (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (N : Numbered (LinkLower.cover (linkFamily D.star v))) :
    (D.linkMark v) ⁻¹' N.cells Finset.univ = univ ∧
    (D.linkMark v) ⁻¹' N.border Finset.univ = {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  have pair := D.vertex_pair cf ad charts v bd hv N
  have rim (i : Fin N.sk.e) :
      i ∈ N.sk.faceBoundary Finset.univ ↔ ∀ j ∈ (N.E i).val, j.val.val ∈ W := by
    simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,pair i]
    split_ifs with h
    · refine iff_of_true (by decide) ?_
      intro j hj
      rcases (N.ends i j).mp hj with rfl|rfl
      · exact h.1
      exact h.2
    refine iff_of_false (by decide) (fun f => h ⟨?_,?_⟩)
    · exact f _ ((N.ends i _).mpr (.inl rfl))
    exact f _ ((N.ends i _).mpr (.inr rfl))
  constructor
  · apply eq_univ_of_forall
    intro x
    obtain ⟨t,ht⟩ := D.link_face cf ad charts v x
    obtain ⟨i,rfl⟩ := N.T.surjective t
    exact ⟨D.link_ne v x,i,Finset.mem_univ _,ht⟩
  ext x
  constructor
  · rintro ⟨_,i,hi,sub⟩
    change x.val ∈ H.interiorSetᶜ
    rw [← D.e.apply_symm_apply x.val,bd]
    intro j hj
    have m := (D.in_star_iff _ _).mpr hj
    obtain ⟨k,rfl⟩ := D.neighbor_of_mem v m
    exact (rim i).mp hi k (sub m)
  intro hx
  obtain ⟨t,ht,e⟩ := D.link_edge charts v bd hv x hx
  obtain ⟨i,rfl⟩ := N.E.surjective t
  exact ⟨D.link_ne v x,i,(rim i).mpr e,ht⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
