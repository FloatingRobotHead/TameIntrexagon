module
public import PieceFill
public import PieceLower
public import MinimalFill

/-!
# A simple cycle in an exact complex of edge multiplicity at most two

A minimal filling is connected across edges, and the cycle itself
provides a free edge. Restricting cycle fillings to this selection gives
the Euler inequality needed for disk recognition.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section

variable (S : Skeleton)

theorem fill_by_exact (ex : S.AllExact) (C : Finset (Fin S.e))
    (cycle : ∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) :
    ∃ A : Finset (Fin S.f), ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ C, x i := by
  have bound : (∑ i ∈ C, readBit i) ∈ LinearMap.range S.d₁.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨y,rfl⟩ := S.allExact_iff.mp ex hx
    rw [LinearMap.sum_apply]
    exact cycle y
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨A,rfl⟩ := dual_support φ
  refine ⟨A,fun x => ?_⟩
  have eq := DFunLike.congr_fun hφ x
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at eq
  exact eq

theorem sum_even (ends : ∀ i, S.left i ≠ S.right i) (C : Finset (Fin S.e))
    (cycle : ∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) (v : Fin S.v) :
    Even (C.filter fun i => S.left i = v ∨ S.right i = v).card := by
  have inc (i : Fin S.e) : S.d₀ (atom v) i =
      if S.left i = v ∨ S.right i = v then 1 else 0 := by
    change atom v (S.left i) + atom v (S.right i) = _
    by_cases h : S.left i = v
    · have ne : S.right i ≠ v := fun e => ends i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  have h := cycle (atom v)
  simp only [inc,Finset.sum_boole] at h
  rw [Nat.even_iff,← ZMod.val_natCast,h,ZMod.val_zero]

theorem simple_cap (tri : S.Triangles) (dis : S.Distinct) (ends : ∀ i, S.left i ≠ S.right i)
    (ex : S.AllExact) (thin : S.thin Finset.univ) (P : Finset (Fin S.e)) (ne : P.Nonempty)
    (deg : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2)
    (simple : ∀ C ⊆ P, (∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card) →
      C = ∅ ∨ C = P) :
    ∃ A, S.faceBoundary A = P ∧ S.dualConnected A ∧ S.free A ∧ S.thin A ∧ 1 ≤ S.euler A := by
  obtain ⟨A,fill,nc,least⟩ :=
    S.minimal_fill_strict P (S.fill_cycle tri ex P deg ends)
  have parity := S.fill_parity dis fill
  have sub := Finset.subset_univ A
  have narrow : S.thin A := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (thin i)
  obtain ⟨i,hi⟩ := ne
  have odd := (parity i).mpr hi
  have free : S.free A := by
    refine ⟨i,?_⟩
    have h := Nat.odd_iff.mp odd
    have k := narrow i
    omega
  have con : S.dualConnected A := by
    refine ⟨(Finset.card_pos.mp odd.pos).mono (Finset.filter_subset _ _),?_⟩
    intro C pos lt
    obtain ⟨Q,eq,ev⟩ := S.boundary_even tri dis ends C
    have outside : ¬ Q ⊆ P := by
      intro h
      rcases simple Q h ev with zero|all
      · exact pos.ne_empty (nc C lt.1 (fun x => by rw [eq,zero,Finset.sum_empty]))
      exact least C lt (fun x => (eq x).trans (by rw [all]))
    obtain ⟨j,hj,un⟩ := Finset.not_subset.mp outside
    have cj := (S.fill_parity dis eq j).mpr hj
    have aj : Odd ((A \ C).filter (fun t => j ∈ S.sidesOf t)).card := by
      have no := mt (parity j).mp un
      have plus := congrArg (fun Z : Finset (Fin S.f) =>
        (Z.filter (fun t => j ∈ S.sidesOf t)).card) (Finset.sdiff_union_of_subset lt.1)
      rw [Finset.filter_union,Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          Finset.sdiff_disjoint)] at plus
      rw [← plus] at no
      simp only [Nat.odd_iff] at no cj ⊢
      omega
    obtain ⟨t,ht⟩ := Finset.card_pos.mp cj.pos
    obtain ⟨u,hu⟩ := Finset.card_pos.mp aj.pos
    obtain ⟨tc,ti⟩ := Finset.mem_filter.mp ht
    obtain ⟨ub,ui⟩ := Finset.mem_filter.mp hu
    exact ⟨j,t,tc,u,ub,ti,ui⟩
  refine ⟨A,?_,con,free,narrow,S.piece_lower_of_fill A con.1 ?_⟩
  · ext j
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,parity]
  refine S.piece_fill tri dis P (fun C h c => simple C h (S.sum_even ends C c))
    thin sub fill ?_
  intro C _ c
  obtain ⟨Y,y⟩ := S.fill_by_exact ex C c
  exact ⟨Y,Finset.subset_univ _,y⟩

end
end WeakSakuma.Terminal.Skeleton
end
