module
public import DoubleBlocks
public import ConvexPair

/-!
# Propagating a double point over a pair of faces

The coordinate projections of a convex pair of faces give two lifts of
the same map into three-space. If the lifts agree at one point then they
agree throughout the pair. Disjoint supports rule out the diagonal.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X]
    {K : Tower.Complex V}

theorem whole_pair (e : StandardDisk ≃ₜ ↥K.points) {g : StandardDisk → X} {q : X → R3}
    (v : V → R3) (cg : Continuous g) (loc : IsLocallyInjective q)
    (linear : ∀ z, q (g z) = affine v (e z))
    {S T : Finset V} (s : present K S) (t : present K T) (dis : Disjoint S T)
    (hit : (facePair K v S T ∩ doubleCoords e g).Nonempty) :
    facePair K v S T ⊆ doubleCoords e g := by
  let A := facePair K v S T
  letI : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (facePair_convex v s t).isPreconnected
  let a : ↥A → ↥K.points := fun p => ⟨p.val.1,p.property.1.1⟩
  let b : ↥A → ↥K.points := fun p => ⟨p.val.2,p.property.2.1.1⟩
  have ca : Continuous a := continuous_subtype_val.fst.subtype_mk _
  have cb : Continuous b := continuous_subtype_val.snd.subtype_mk _
  have eq : q ∘ (g ∘ e.symm ∘ a) = q ∘ (g ∘ e.symm ∘ b) := by
    funext p
    simp only [comp_apply,linear,e.apply_symm_apply]
    exact p.property.2.2
  obtain ⟨_,hy,z,hz,rfl⟩ := hit
  let y : ↥A := ⟨pairCoords e z,hy⟩
  have start : g (e.symm (a y)) = g (e.symm (b y)) := by
    change g (e.symm (e z.1)) = g (e.symm (e z.2))
    rw [e.symm_apply_apply,e.symm_apply_apply]
    exact hz.2
  have lifts := (T2Space.isSeparatedMap q).eq_of_comp_eq loc
    (cg.comp (e.symm.continuous.comp ca)) (cg.comp (e.symm.continuous.comp cb)) eq y start
  intro p hp
  let u : ↥A := ⟨p,hp⟩
  have sep : (a u,b u) ∈ separated K := by
    intro i
    by_cases h : i ∈ S
    · exact Or.inr (hp.2.1.2 i (Finset.disjoint_left.mp dis h))
    exact Or.inl (hp.1.2 i h)
  refine ⟨(e.symm (a u),e.symm (b u)),
    ⟨e.symm.injective.ne (separated_ne sep),congrFun lifts u⟩,?_⟩
  simp only [pairCoords,e.apply_symm_apply]
  rfl

end
end WeakSakuma.Position
end
