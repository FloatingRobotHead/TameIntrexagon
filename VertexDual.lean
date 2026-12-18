module
public import TerminalEuler
public import Piece

/-!
# Dual connectivity in a vertex link

An incident tetrahedron gives a link triangle. An incident triangle
gives a link edge, and deleting the vertex preserves the two inclusions.
A separating set of link triangles would therefore define a nonconstant
two-valued coloring on the incident tetrahedra.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section
variable {V X : Type} (U : V → Set X) (v : V)
  (N : Numbered (LinkLower.cover (linkFamily U v)))

def vertex_faces : {s : Overlap U 4 // v ∈ s.val} ≃ Fin N.sk.f :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 3))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (Or.inl (by decide))⟩).trans
    ((LinkLower.forget (linkFamily U v) 3).symm.trans N.T.symm)

def vertex_edges : {s : Overlap U 3 // v ∈ s.val} ≃ Fin N.sk.e :=
  (Equiv.ofBijective (Overlap.dropVertex U v (k := 2))
    ⟨Overlap.drop_inj U v,Overlap.drop_surj U v (Or.inl (by decide))⟩).trans
    ((LinkLower.forget (linkFamily U v) 2).symm.trans N.E.symm)

theorem vertex_sides (a : {s : Overlap U 3 // v ∈ s.val})
    (b : {s : Overlap U 4 // v ∈ s.val}) :
    vertex_edges U v N a ∈ N.sk.sidesOf (vertex_faces U v N b) ↔ a.val.val ⊆ b.val.val := by
  rw [N.sides,← LinkLower.forget_subset]
  have ea : LinkLower.forget (linkFamily U v) 2 (N.E (vertex_edges U v N a)) =
      Overlap.dropVertex U v (k := 2) a := by
    simp [vertex_edges]
  have eb : LinkLower.forget (linkFamily U v) 3 (N.T (vertex_faces U v N b)) =
      Overlap.dropVertex U v (k := 3) b := by
    simp [vertex_faces]
  rw [ea,eb]
  exact Overlap.drop_sub U v

theorem vertex_dual (tet : ∃ s : Overlap U 4, v ∈ s.val)
    (con : ∀ w : {s : Overlap U 4 // v ∈ s.val} → Bit,
      (∀ i j, (∃ t : Overlap U 3, v ∈ t.val ∧ t.val ⊆ i.val.val ∧ t.val ⊆ j.val.val) →
        w i = w j) → ∀ i j, w i = w j) :
    N.sk.dualConnected Finset.univ := by
  let F := vertex_faces U v N
  obtain ⟨s,hs⟩ := tet
  refine ⟨⟨F ⟨s,hs⟩,Finset.mem_univ _⟩,?_⟩
  intro C ne sub
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset sub
  by_contra bad
  let w (a : {s : Overlap U 4 // v ∈ s.val}) : Bit := if F a ∈ C then 1 else 0
  have const := con w (by
    rintro a b ⟨t,ht,ha,hb⟩
    have sa := (vertex_sides U v N ⟨t,ht⟩ a).mpr ha
    have sb := (vertex_sides U v N ⟨t,ht⟩ b).mpr hb
    have eq : F a ∈ C ↔ F b ∈ C := by
      constructor
      · intro ca
        by_contra cb
        exact bad ⟨_,F a,ca,F b,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,cb⟩,sa,sb⟩
      intro cb
      by_contra ca
      exact bad ⟨_,F b,cb,F a,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ca⟩,sb,sa⟩
    simp only [w,eq])
  have e := const (F.symm i) (F.symm j)
  simp [w,hi,hj] at e

end
end WeakSakuma.Terminal
end
