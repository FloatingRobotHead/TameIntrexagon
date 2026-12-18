module
public import FieldExist
public import FieldTube
public import FieldGerm
public import ReplacementSquare

/-!
# A full double-cover step for a triangulated disk

Arbitrarily small perturbations fixed on a collar admit the required
simultaneous surgery. The resulting disk downstairs is an embedding
with the prescribed boundary. Its parametrization is topological.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Position Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U}

namespace Position
theorem Mesh.Positioned.transverse {M : Mesh q D} (pos : M.Positioned E)
    (protect : M.Protected E) (two : p.Two) (loc : IsLocallyInjective q)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    Nonempty (TransverseCircles E.shadow U) := by
  obtain ⟨C⟩ := pos.capped protect two loc
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  obtain ⟨v,gen,_,lin⟩ := pos.1
  have data := Mesh.collision_data protect loc gen lin
  have t := AtMostTwo.proj two E.emb.injective
  obtain ⟨a,b,seg⟩ := data.pieces_exist t
  let R : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨data,a,b,seg⟩
  obtain ⟨G,field⟩ := R.field_exists inj
  have H : TubeField v (doubleCoords M.coord E.shadow) G M.K :=
    ⟨field.1,field.motion,field.tube inj⟩
  exact H.transverse lin home op loc E.continuous t C

theorem Mesh.canPerturb (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) : CanPerturb D := by
  intro W ow mem
  obtain ⟨N,on',dn,safe⟩ := clear_near two D M.clear
  obtain ⟨E,e,fixed,pos⟩ := M.position two cq loc home op (ow.inter on') ⟨mem,dn⟩
  have protect : M.Protected E := safe _ e.2 E.emb.injective
  obtain ⟨T⟩ := pos.transverse protect two loc home op
  exact ⟨E,e.1,⟨M.c,M.small,fixed⟩,T.bands two E.emb.isEmbedding⟩

theorem Mesh.descend (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) : Spans a U := by
  obtain ⟨E,_,_,⟨data⟩⟩ := M.canPerturb two cq loc home op univ isOpen_univ (mem_univ _)
  exact E.resolved two data

theorem TriangleMap.descend (M : TriangleMap (q ∘ D.shadow)) (two : p.Two)
    (cq : Continuous q) (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U)
    (op : IsOpen U) (ia : Injective a) (out : ∀ s, a s ∉ U) : Spans a U := by
  obtain ⟨N⟩ := M.mesh two ia out
  exact N.descend two cq loc home op

end Position

theorem Upstairs.descend_of_square (D : Upstairs p a U) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (ia : Injective a) (out : ∀ s, a s ∉ U)
    (rep : PLReplace (q ∘ p.q) (D.d ∘ diskBoundary) (p.q ⁻¹' U)) : Spans a U := by
  obtain ⟨E,_,⟨N⟩⟩ := D.mesh_from_square cq two ia out rep
  exact N.descend two cq loc home op

end
end WeakSakuma
end
