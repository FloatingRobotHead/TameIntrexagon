module
public import FaceSegments
public import SignTurn
public import DiskOrientation
public import OrientedCircles

/-!
# Orientation at an edge of the actual disk

The chord of a segment and the two ordered triangle normals define
a scalar sign. It changes on exchanging the sheets. At a common end
of two segments the outgoing signs differ, since the two triangles
of the bent sheet induce opposite signs on their common edge.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

namespace Decomposition
variable (D : Decomposition K v W B)

def sign (_D : Decomposition K v W B) (u : Orientation V) (i : Pieces K B) := pairSign u v i.val.1 i.val.2

theorem left (i) : D.a i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact left_mem_segment ..

theorem right (i) : D.b i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact right_mem_segment ..

def other (i : Pieces K B) : Pieces K B := by
  refine ⟨i.val.swap,?_⟩
  obtain ⟨x,hx,a,b⟩ := i.property
  exact ⟨x.swap,D.data.swap x hx,b,a⟩

theorem ends_swap (i) (x) (ep : x = D.a i ∨ x = D.b i) :
    x.swap = D.a (D.other i) ∨ x.swap = D.b (D.other i) := by
  have m : x ∈ facePair K v i.val.1 i.val.2 := by
    rcases ep with rfl | rfl
    · exact D.left i
    · exact D.right i
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  have n := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp ep
  exact (pair_endpoints D.data.generic ok.flip t s (flip_pair m) (D.seg (D.other i))).mpr n.symm

theorem endpoints_swap (i) :
    ((D.a i).swap = D.a (D.other i) ∧ (D.b i).swap = D.b (D.other i)) ∨
     ((D.a i).swap = D.b (D.other i) ∧ (D.b i).swap = D.a (D.other i)) := by
  have ne : (D.a i).swap ≠ (D.b i).swap := fun e => D.ne i (congrArg Prod.swap e)
  rcases D.ends_swap i _ (.inl rfl) with a|a <;>
    rcases D.ends_swap i _ (.inr rfl) with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (ne (a.trans b.symm)).elim

theorem pair_of_ends (i x y) (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    x ∈ facePair K v i.val.1 i.val.2 ∧ y ∈ facePair K v i.val.1 i.val.2 ∧ x ≠ y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨D.left i,D.right i,D.ne i⟩
  · exact ⟨D.right i,D.left i,(D.ne i).symm⟩

variable {u : Orientation V}

theorem adjacent (inj : u.Coherent K) (i j) (diff : i ≠ j) (x y z)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    D.sign u i x y * D.sign u j x z < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨ok',s',t',_⟩ := D.data.info j
  obtain ⟨a,b,c⟩ := D.pair_of_ends i x y e
  obtain ⟨d,g,h⟩ := D.pair_of_ends j x z f
  exact pairSign_turn inj D.data.generic ok ok' s t s' t' (fun eq => diff (Subtype.ext eq))
    a b d g c h

theorem nz (inj : u.Coherent K) (i) : D.sign u i (D.a i) (D.b i) ≠ 0 := by
  obtain ⟨j,k,ne,degree⟩ := D.degree (D.a i) ⟨i,.inl rfl⟩
  have otherEnd : ∃ l, i ≠ l ∧ (D.a i = D.a l ∨ D.a i = D.b l) := by
    rcases (degree i).mp (.inl rfl) with e|e
    · exact ⟨k,e ▸ ne,(degree k).mpr (.inr rfl)⟩
    · exact ⟨j,e ▸ ne.symm,(degree j).mpr (.inl rfl)⟩
  obtain ⟨l,d,h⟩ := otherEnd
  have occ : ∃ z, D.a i = D.a l ∧ z = D.b l ∨ D.a i = D.b l ∧ z = D.a l :=
    h.elim (fun e => ⟨_,.inl ⟨e,rfl⟩⟩) (fun e => ⟨_,.inr ⟨e,rfl⟩⟩)
  obtain ⟨z,e⟩ := occ
  have lt := D.adjacent inj i l d _ _ z (.inl ⟨rfl,rfl⟩) e
  exact left_ne_zero_of_mul lt.ne

end Decomposition

variable [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U} {M : Mesh q D}

theorem Mesh.Positioned.circles (pos : M.Positioned E) (protect : M.Protected E)
    (two : p.Two) (loc : IsLocallyInjective q) :
    ∃ (L : Type) (_ : Fintype L) (δ : L → T → StandardDisk),
      (∀ i, IsEmbedding (δ i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (δ i)) (range (δ j))) ∧
      (∀ z, (∃ w, z ≠ w ∧ E.shadow z = E.shadow w) ↔ ∃ i s, δ i s = z) ∧
      ∀ i, IsEmbedding (E.shadow ∘ δ i) := by
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  obtain ⟨v,gen,_,lin⟩ := pos.1
  have d := Mesh.collision_data protect loc gen lin
  obtain ⟨l,r,eq⟩ := d.pieces_exist (AtMostTwo.proj two E.emb.injective)
  let F : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨d,l,r,eq⟩
  exact oriented_circles M.coord (AtMostTwo.proj two E.emb.injective) E.continuous
    F.a F.b F.cover F.ne F.meet F.degree (F.sign u)
    (fun i => ⟨F.other i,F.endpoints_swap i,pairSign_swap u v _ _⟩) (F.nz inj)
    (fun i x y => pairSign_neg u v _ _ y x) (F.adjacent inj)

end
end WeakSakuma.Position
end
