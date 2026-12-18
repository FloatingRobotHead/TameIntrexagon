module
public import Piece

/-!
# Euler upper bound for a connected piece with a free edge

Restrict the two coboundaries to the used vertices, edges and triangles.
The first kernel contains only constants by propagation along adjacent
triangles. The second map has full rank by the free edge and propagation
of the dual cycle equation across each shared edge.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function Module
noncomputable section
namespace PieceRank

variable {α : Type} [DecidableEq α]

def extend (s : Finset α) : Bits s →ₗ[Bit] Bits α :=
  LinearMap.pi fun i => if hi : i ∈ s then readBit (⟨i,hi⟩ : ↥s) else 0

theorem extend_val (s : Finset α) (x : Bits s) (i : ↥s) : extend s x i.val = x i := by
  simp only [extend,LinearMap.pi_apply,dif_pos i.property]
  rfl

theorem extend_atom [Fintype α] (s : Finset α) (i : ↥s) :
    extend s (atom i) = atom i.val := by
  funext a
  by_cases ha : a ∈ s
  · rw [show extend s (atom i) a = atom i ⟨a,ha⟩ from extend_val _ _ ⟨a,ha⟩]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,Subtype.ext_iff]
  have ne : a ≠ i.val := by rintro rfl; exact ha i.property
  simp [extend,ha,atom,Pi.basisFun_apply,ne]

variable (S : Skeleton) (A : Finset (Fin S.f))

def dV : Bits (S.usedVertices A) →ₗ[Bit] Bits (S.usedEdges A) :=
  LinearMap.pi fun a => (readBit a.val).comp (S.d₀.comp (extend (S.usedVertices A)))

def dE : Bits (S.usedEdges A) →ₗ[Bit] Bits A :=
  LinearMap.pi fun t => (readBit t.val).comp (S.d₁.comp (extend (S.usedEdges A)))

theorem column (dis : S.Distinct) (a : ↥(S.usedEdges A)) (t : ↥A) :
    dE S A (atom a) t = if a.val ∈ S.sidesOf t.val then 1 else 0 := by
  change S.d₁ (extend (S.usedEdges A) (atom a)) t.val = _
  rw [extend_atom,side_bit dis]

theorem complex (tri : S.Triangles) (dis : S.Distinct) :
    LinearMap.range (dV S A) ≤ LinearMap.ker (dE S A) := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  have h : S.d₁ (S.d₀ (extend (S.usedVertices A) x)) = 0 :=
    LinearMap.mem_ker.mp (S.complex tri ⟨_,rfl⟩)
  change S.d₁ (extend (S.usedEdges A) (dV S A x)) t.val = 0
  refine Eq.trans ?_ (congrFun h t.val)
  rw [by_sides dis,by_sides dis]
  refine Finset.sum_congr rfl fun i hi => ?_
  have m : i ∈ S.usedEdges A := Finset.mem_biUnion.mpr ⟨t.val,t.property,hi⟩
  exact extend_val (S.usedEdges A) (dV S A x) ⟨i,m⟩

/-- Distinct triangles sharing an edge. -/
def Adj (t u : ↥A) : Prop :=
  t ≠ u ∧ ∃ i, i ∈ S.sidesOf t.val ∧ i ∈ S.sidesOf u.val

theorem paths (conn : S.dualConnected A) (r : ↥A) :
    ∀ t, Relation.ReflTransGen (Adj S A) r t := by
  classical
  apply connected_by_cuts
  intro U hu hv
  let C := A.filter fun t => ∃ h : t ∈ A, (⟨t,h⟩ : ↥A) ∈ U
  have mem (t : ↥A) : t.val ∈ C ↔ t ∈ U := by simp [C,t.property]
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have ss : C ⊂ A := ⟨Finset.filter_subset _ _,fun h => hv ((mem v).mp (h v.property))⟩
  obtain ⟨i,t,ht,w,hw,a,b⟩ := conn.2 C ⟨u.val,(mem u).mpr hu⟩ ss
  obtain ⟨hw,nw⟩ := Finset.mem_sdiff.mp hw
  let t' : ↥A := ⟨t,ss.1 ht⟩
  let w' : ↥A := ⟨w,hw⟩
  have ne : t' ≠ w' := by
    intro e
    have eq : t = w := congrArg Subtype.val e
    exact nw (eq ▸ ht)
  exact ⟨t',(mem t').mp ht,w',fun h => nw ((mem w').mpr h),ne,i,a,b⟩

theorem across (dis : S.Distinct) (thin : S.thin A) (t u : ↥A) (adj : Adj S A t u) :
    Across (dE S A) t u := by
  obtain ⟨ne,i,hi,hj⟩ := adj
  have nv : t.val ≠ u.val := fun e => ne (Subtype.ext e)
  have eq : ({t.val,u.val} : Finset (Fin S.f)) = A.filter (fun q => i ∈ S.sidesOf q) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨t.property,hi⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨u.property,hj⟩)⟩
    rw [Finset.card_pair nv]
    exact thin i
  have mem (q : ↥A) : i ∈ S.sidesOf q.val ↔ q = t ∨ q = u := by
    have h := Finset.ext_iff.mp eq q.val
    simpa only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter,q.property,true_and,Subtype.val_inj] using h.symm
  let a : ↥(S.usedEdges A) := ⟨i,Finset.mem_biUnion.mpr ⟨t.val,t.property,hi⟩⟩
  refine ⟨a,?_⟩
  funext q
  rw [column S A dis]
  change (if i ∈ S.sidesOf q.val then (1 : Bit) else 0) = _
  simp only [mem]
  by_cases h : q = t
  · subst q
    simp [atom,Pi.basisFun_apply,ne]
  simp [atom,Pi.basisFun_apply,Pi.single_apply,h]

theorem full (dis : S.Distinct) (conn : S.dualConnected A) (fr : S.free A) (thin : S.thin A) :
    finrank Bit (LinearMap.range (dE S A)) = A.card := by
  obtain ⟨i,hi⟩ := fr
  obtain ⟨q,eq⟩ := Finset.card_eq_one.mp hi
  have h : q ∈ A.filter (fun t => i ∈ S.sidesOf t) := eq.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp h
  let t : ↥A := ⟨q,hq⟩
  let a : ↥(S.usedEdges A) := ⟨i,Finset.mem_biUnion.mpr ⟨q,hq,hq'⟩⟩
  have joined : Joined (dE S A) :=
    ⟨t,fun u => Relation.ReflTransGen.mono (across S A dis thin) _ _ (paths S A conn t u)⟩
  rw [← Fintype.card_coe A]
  refine full_rank joined ⟨a,t,?_⟩
  funext u
  have mem : i ∈ S.sidesOf u.val ↔ u = t := by
    simpa [u.property,t,Subtype.ext_iff] using Finset.ext_iff.mp eq u.val
  rw [column S A dis]
  change (if i ∈ S.sidesOf u.val then (1 : Bit) else 0) = _
  simp [mem,atom,Pi.basisFun_apply,Pi.single_apply]

theorem constant (tri : S.Triangles) (conn : S.dualConnected A)
    (x : LinearMap.ker (dV S A)) (r : ↥A) (v : ↥(S.usedVertices A)) :
    extend (S.usedVertices A) x.val (S.left (S.i r.val)) = x.val v := by
  let y := extend (S.usedVertices A) x.val
  let val (t : ↥A) := y (S.left (S.i t.val))
  have edge (t : ↥A) {i} (hi : i ∈ S.sidesOf t.val) : y (S.left i) = y (S.right i) := by
    have used : i ∈ S.usedEdges A := Finset.mem_biUnion.mpr ⟨t.val,t.property,hi⟩
    have z : y (S.left i) + y (S.right i) = 0 :=
      congrFun (LinearMap.mem_ker.mp x.property) ⟨i,used⟩
    exact (eq_neg_of_add_eq_zero_left z).trans (ZMod.neg_eq_self_mod_two _)
  have face (t : ↥A) {i} (hi : i ∈ S.sidesOf t.val) : val t = y (S.left i) := by
    have ends {a u w} (ha : a ∈ S.sidesOf t.val) (e : S.Ends a u w) :
        y (S.left a) = y u ∧ y (S.left a) = y w := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨rfl,edge t ha⟩
      exact ⟨edge t ha,rfl⟩
    obtain ⟨u,w,z,e,f,g⟩ := tri t.val
    have first := ends (by simp [sidesOf]) e
    simp only [sidesOf,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rfl
    · exact first.2.trans (ends (by simp [sidesOf]) f).1.symm
    exact first.1.trans (ends (by simp [sidesOf]) g).2.symm
  have same (t : ↥A) : val r = val t := by
    have p := paths S A conn r t
    induction p with
    | refl => rfl
    | @tail t u _ a ih =>
      obtain ⟨_,i,hi,hj⟩ := a
      exact (ih.trans (face t hi)).trans (face u hj).symm
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp v.property
  obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp hi
  refine ((same ⟨t,ht⟩).trans (face ⟨t,ht⟩ hit)).trans ?_
  rw [← extend_val _ x.val v]
  change y (S.left i) = y v.val
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h|h
  · rw [h]
  rw [h,edge ⟨t,ht⟩ hit]

theorem kernel (tri : S.Triangles) (conn : S.dualConnected A) :
    finrank Bit (LinearMap.ker (dV S A)) ≤ 1 := by
  obtain ⟨t,ht⟩ := conn.1
  let r : ↥A := ⟨t,ht⟩
  let f := ((readBit (S.left (S.i t))).comp (extend (S.usedVertices A))).domRestrict
    (LinearMap.ker (dV S A))
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext v
    exact ((constant S A tri conn x r v).symm.trans h).trans (constant S A tri conn y r v)
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

end PieceRank

open PieceRank

theorem piece_upper (S : Skeleton) (A : Finset (Fin S.f)) (tri : S.Triangles)
    (dis : S.Distinct) (conn : S.dualConnected A) (fr : S.free A) (thin : S.thin A) :
    S.euler A ≤ 1 := by
  have v := (dV S A).finrank_range_add_finrank_ker
  have e := (dE S A).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe] at v e
  have bound := PieceRank.kernel S A tri conn
  have fullrank := PieceRank.full S A dis conn fr thin
  have sub := Submodule.finrank_mono (PieceRank.complex S A tri dis)
  unfold euler
  omega

end
end WeakSakuma.Terminal.Skeleton
end
