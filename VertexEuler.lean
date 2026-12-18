module
public import BoundaryDiskChain
public import VertexDual

/-!
# The full link of a boundary vertex

Dropping the chosen vertex identifies the triangles through it with link
edges. Their two possible coface counts distinguish the boundary edges.
Purity ensures that the Euler count of the cover uses exactly the
vertices and edges of the full set of link triangles.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

namespace Terminal
variable {V X : Type} (U : V → Set X) (v : V)
    (N : Numbered (LinkLower.cover (linkFamily U v)))

private theorem incident_count (t : {s : Overlap U 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges U v N t ∈ N.sk.sidesOf a).card =
      {s : Overlap U 4 | t.val.val ⊆ s.val}.ncard := by
  have inc (s : Overlap U 4) (hs : t.val.val ⊆ s.val) : v ∈ s.val := hs t.property
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun s hs => vertex_faces U v N ⟨s,inc s hs⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (vertex_sides U v N t _).mpr hs
  · intro s r hs hr e
    exact congrArg Subtype.val ((vertex_faces U v N).injective e)
  intro a ha
  obtain ⟨s,rfl⟩ := (vertex_faces U v N).surjective a
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at ha
  exact ⟨s.val,(vertex_sides U v N t s).mp ha,rfl⟩

private theorem ends_in (W : Set V) (hv : v ∈ W) (i : Fin N.sk.e)
    (t : Overlap U 3) (ht : v ∈ t.val)
    (eq : LinkLower.forget (linkFamily U v) 2 (N.E i) =
      Overlap.dropVertex U v (k := 2) ⟨t,ht⟩) :
    (↑t.val : Set V) ⊆ W ↔
      (N.v (N.sk.left i)).val.val ∈ W ∧ (N.v (N.sk.right i)).val.val ∈ W := by
  let f := Embedding.subtype (fun j => (linkFamily U v j).Nonempty)
  have e : (N.E i).val.map f = t.val.subtype (· ≠ v) := congrArg Subtype.val eq
  constructor
  · intro h
    have p (j) (hj : j ∈ (N.E i).val) : j.val.val ∈ W := by
      have a : f j ∈ (N.E i).val.map f := Finset.mem_map.mpr ⟨j,hj,rfl⟩
      rw [e] at a
      exact h (Finset.mem_subtype.mp a)
    exact ⟨p _ ((N.ends _ _).mpr (.inl rfl)),p _ ((N.ends _ _).mpr (.inr rfl))⟩
  rintro ⟨l,r⟩ j hj
  by_cases ne : j = v
  · exact ne.symm ▸ hv
  have a : (⟨j,ne⟩ : {k // k ≠ v}) ∈ t.val.subtype (· ≠ v) := Finset.mem_subtype.mpr hj
  rw [← e] at a
  obtain ⟨k,hk,eqk⟩ := Finset.mem_map.mp a
  have m : k.val.val = j := congrArg Subtype.val eqk
  rw [← m]
  rcases (N.ends _ _).mp hk with h|h
  · rwa [h]
  · rwa [h]

end Terminal

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    (cf : Continuous F) (ad : P.Adapted m) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (hv : v ∈ W) (N : Numbered (LinkLower.cover (linkFamily D.star v)))
include cf ad charts bd hv

theorem vertex_pair (i : Fin N.sk.e) :
    (Finset.univ.filter fun t => i ∈ N.sk.sidesOf t).card =
      if (N.v (N.sk.left i)).val.val ∈ W ∧ (N.v (N.sk.right i)).val.val ∈ W then 1 else 2 := by
  obtain ⟨t,rfl⟩ := (vertex_edges D.star v N).surjective i
  have e : LinkLower.forget (linkFamily D.star v) 2 (N.E (vertex_edges D.star v N t)) =
      Overlap.dropVertex D.star v (k := 2) t := by simp [vertex_edges]
  rw [incident_count D.star v N t,D.coface_pair cf ad charts bd,
    ends_in D.star v N W hv _ t.val t.property e]
  split_ifs <;> rfl

private theorem vertex_free : N.sk.free Finset.univ := by
  obtain ⟨x,hx⟩ := D.star_nonempty v
  let a : Overlap (induced D.star W) 1 :=
    ⟨{⟨v,hv⟩},Finset.card_singleton _,x,by simpa using hx⟩
  obtain ⟨t,h⟩ := D.boundary_cofaces charts bd (by decide) a
  let t' := includeFace D.star W t
  have ht : v ∈ t'.val :=
    Finset.mem_map.mpr ⟨⟨v,hv⟩,h (Finset.mem_singleton_self _),rfl⟩
  have sub : (↑t'.val : Set D.V) ⊆ W := (include_range D.star W t').mp (mem_range_self t)
  refine ⟨vertex_edges D.star v N ⟨t',ht⟩,?_⟩
  rw [incident_count,D.coface_pair cf ad charts bd,if_pos sub]

omit bd hv in
private theorem vertex_pure {k : ℕ} (pos : 0 < k)
    (t : Overlap (LinkLower.cover (linkFamily D.star v)) k) :
    ∃ s : Overlap (LinkLower.cover (linkFamily D.star v)) 3, t.val ⊆ s.val := by
  obtain ⟨a,e⟩ := Overlap.drop_surj D.star v (k := k) (Or.inl pos)
    (LinkLower.forget _ k t)
  obtain ⟨b,sub⟩ := D.overlap_cofaces (D.pure cf ad charts) a.val
  refine ⟨(LinkLower.forget _ 3).symm (Overlap.dropVertex D.star v (k := 3)
    ⟨b,sub a.property⟩),?_⟩
  rw [← LinkLower.forget_subset,Equiv.apply_symm_apply,← e]
  exact (Overlap.drop_sub D.star v).mpr sub

theorem vertex_euler :
    N.sk.free Finset.univ ∧ N.sk.thin Finset.univ ∧ 1 ≤ N.sk.euler Finset.univ := by
  have free := D.vertex_free cf ad charts v bd hv N
  refine ⟨free,?_,?_⟩
  · intro i
    rw [D.vertex_pair cf ad charts v bd hv N]
    split <;> decide
  obtain ⟨a,_⟩ := free
  have ne : ∃ i, (linkFamily D.star v i).Nonempty := ⟨_,(N.v (N.sk.left a)).property⟩
  have lower := link_lower _ (D.link_exact cf charts v) ne
  obtain ⟨cov,faces⟩ := overlap_full_cover _ N.sk N.v N.E N.T N.ends N.sides
    (fun i => i.property) (D.vertex_pure cf ad charts v)
  have edges : N.sk.usedEdges Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨t,ht⟩ := faces i
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,ht⟩
  have verts : N.sk.usedVertices Finset.univ = Finset.univ := by
    rw [Skeleton.usedVertices,edges]
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨a,h⟩ := cov i
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,by simpa using h⟩
  rw [← Nat.card_congr (N.v.trans (LinkLower.single _)),
    ← Nat.card_congr (N.E.trans (LinkLower.forget _ 2)),
    ← Nat.card_congr (N.T.trans (LinkLower.forget _ 3)),
    Nat.card_fin,Nat.card_fin,Nat.card_fin] at lower
  rw [Skeleton.euler,verts,edges]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
