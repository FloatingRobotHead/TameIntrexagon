module
public import BlendGerm
public import FlatTriangles
public import FlatDisk
public import FlatTower
public import MeshDescent

/-!
# Descent preserving finite plane covers

We can triangulate the projection anew at every level. The replacement
bands satisfy the same plane condition as the unmodified part.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Position Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U}

namespace Position
theorem Mesh.Positioned.flat_descend {M : Mesh q D} (pos : M.Positioned E)
    (protect : M.Protected E) (two : p.Two) (loc : IsLocallyInjective q)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    FlatSpan q a U := by
  obtain ⟨C⟩ := pos.capped protect two loc
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  obtain ⟨v,gen,_,lin⟩ := pos.1
  have data := Mesh.collision_data protect loc gen lin
  have t := AtMostTwo.proj two E.emb.injective
  obtain ⟨a,b,seg⟩ := data.pieces_exist t
  let R : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨data,a,b,seg⟩
  obtain ⟨G,field⟩ := R.field_exists inj
  have fc := field.flat_crossings inj lin home op loc E.continuous t C
  let T : TriangleMap (q ∘ E.shadow) := ⟨M.V,M.K,M.dim,M.coord,v,lin⟩
  exact C.flat_resolve fc two E.emb.isEmbedding E.edge E.inside T.planes

theorem Mesh.descend_flat (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    FlatSpan q a U := by
  obtain ⟨N,on',dn,safe⟩ := clear_near two D M.clear
  obtain ⟨E,e,_,pos⟩ := M.position two cq loc home op on' dn
  exact pos.flat_descend (safe _ e E.emb.injective) two loc home op

end Position

theorem flat_step (D : Upstairs p a U) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (ia : Injective a) (out : ∀ s, a s ∉ U) (lines : FlatCover (range (q ∘ a)) 1)
    (planes : FlatCover (range (q ∘ D.shadow)) 2) : FlatSpan q a U := by
  have edge : (q ∘ D.shadow) ∘ diskBoundary = q ∘ a := funext fun s => congrArg q (D.edge s)
  obtain ⟨T⟩ := Position.flat_disk (cq.comp D.continuous) (local_comp D.continuous D.locally loc)
    planes (by rw [edge]; exact lines)
  obtain ⟨M⟩ := TriangleMap.mesh (q:=q) (D:=D) T two ia out
  exact M.descend_flat two cq loc home op

end
end WeakSakuma
end
