module
public import BoundaryDiskChain
public import PieceFill
public import PieceLower
public import PieceUpper

/-!
# Two sides of the marked cycle

On the terminal boundary, take a minimal filling, then minimize
again inside its complement. The two selections are disjoint as
sets of triangles. Every cycle in either selection bounds there.
In particular each selection has Euler characteristic one.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation.Numbering
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} {D : H.Triangulation}
  {N : D.Numbering} {L A : Finset (Fin N.sk.f)}

theorem SurfaceData.thin (d : N.SurfaceData L) : N.sk.thin L := by
  intro i
  by_cases h : i ∈ N.sk.usedEdges L
  · exact (d.paired i h).le
  have e : (L.filter fun t => i ∈ N.sk.sidesOf t) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    exact h (Finset.mem_biUnion.mpr ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩)
  simp [e]

theorem SurfaceData.closed (d : N.SurfaceData L) (x : Vec N.sk.e) :
    ∑ t ∈ L, N.sk.d₁ x t = 0 := by
  have empty : N.sk.faceBoundary L = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have odd := (Finset.mem_filter.mp hi).2
    have pos := odd.pos
    obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
    have m := Finset.mem_filter.mp ht
    rw [d.paired i (Finset.mem_biUnion.mpr ⟨t,m.1,m.2⟩)] at odd
    exact (by decide : ¬ Odd (2 : ℕ)) odd
  rw [N.sk.boundary_sum N.distinct,empty,Finset.sum_empty]

theorem SurfaceData.two (d : N.SurfaceData L) (em : IsClosedEmbedding H.curve) :
    ∃ A B, A ⊆ L ∧ B ⊆ L ∧ Disjoint A B ∧ N.ChainFilling A ∧ N.ChainFilling B := by
  obtain ⟨Y,y⟩ := N.fill em
  have cycle (z : Vec N.sk.v) : ∑ i ∈ N.rimEdges, N.sk.d₀ z i = 0 := by
    have zero := LinearMap.mem_ker.mp (N.sk.complex N.triangles ⟨z,rfl⟩)
    rw [← y.boundary,zero]
    simp
  obtain ⟨C,sub,c⟩ := d.fills N.rimEdges d.marked cycle
  obtain ⟨A,subA,a,na,ma⟩ := N.sk.minimal_part N.rimEdges C c
  have s := subA.trans sub
  have other := N.sk.dual_part N.rimEdges s d.closed a
  obtain ⟨B,subB,b,nb,mb⟩ := N.sk.minimal_part N.rimEdges (L \ A) other
  exact ⟨A,B,s,subB.trans Finset.sdiff_subset,Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp (subB k)).2 h),
    ⟨y.marked,y.valence,a,N.sk.fill_parity N.distinct a,na,ma⟩,
    ⟨y.marked,y.valence,b,N.sk.fill_parity N.distinct b,nb,mb⟩⟩

theorem simple_sum (N : D.Numbering) (em : IsClosedEmbedding H.curve)
    (C : Finset (Fin N.sk.e)) (sub : C ⊆ N.rimEdges)
    (cycle : ∀ z : Vec N.sk.v, ∑ i ∈ C, N.sk.d₀ z i = 0) :
    C = ∅ ∨ C = N.rimEdges := by
  apply D.simple_cycle N.sk N.v N.nerve em sub
  intro v
  have inc (i : Fin N.sk.e) : N.sk.d₀ (atom v) i =
      if N.sk.left i = v ∨ N.sk.right i = v then 1 else 0 := by
    change atom v (N.sk.left i) + atom v (N.sk.right i) = _
    by_cases h : N.sk.left i = v
    · have ne : N.sk.right i ≠ v := fun e => N.nerve.distinct i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  have h := cycle (atom v)
  simp only [inc,Finset.sum_boole] at h
  rw [Nat.even_iff,← ZMod.val_natCast,h,ZMod.val_zero]

structure SideData (N : D.Numbering) (A : Finset (Fin N.sk.f)) : Prop where
  chain : N.ChainFilling A
  rim : N.sk.faceBoundary A = N.rimEdges
  connected : N.sk.dualConnected A
  free : N.sk.free A
  thin : N.sk.thin A
  fills : ∀ C ⊆ N.sk.usedEdges A, (∀ z : Vec N.sk.v, ∑ i ∈ C, N.sk.d₀ z i = 0) →
    ∃ Y ⊆ A, ∀ x : Vec N.sk.e, ∑ t ∈ Y, N.sk.d₁ x t = ∑ i ∈ C, x i
  euler : N.sk.euler A = 1

theorem SurfaceData.side (d : N.SurfaceData L) (em : IsClosedEmbedding H.curve)
    (sub : A ⊆ L) (a : N.ChainFilling A) : N.SideData A := by
  have thin : N.sk.thin A := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (d.thin i)
  obtain ⟨i,hi⟩ := a.marked
  have odd := (a.parity i).mpr hi
  have one : (A.filter fun t => i ∈ N.sk.sidesOf t).card = 1 := by
    have h := Nat.odd_iff.mp odd
    have k := thin i
    omega
  have free : N.sk.free A := ⟨i,one⟩
  have con : N.sk.dualConnected A := by
    refine ⟨(Finset.card_pos.mp odd.pos).mono (Finset.filter_subset _ _),?_⟩
    intro C ne lt
    obtain ⟨j,_,r⟩ := a.connected em C ne lt
    exact ⟨j,r⟩
  have fills := N.sk.piece_fill N.triangles N.distinct N.rimEdges (N.simple_sum em)
    d.thin sub a.boundary d.fills
  have eq := le_antisymm (N.sk.piece_upper A N.triangles N.distinct con free thin)
    (N.sk.piece_lower_of_fill A con.1 fills)
  refine ⟨a,?_,con,free,thin,fills,eq⟩
  ext i
  simp only [Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,a.parity]

end
end WeakSakuma.Presentation.Rise.Triangulation.Numbering
end
