module
public import SakumaIII

/-!
# Edge incidence count on a triangulated boundary

Every nonzero even degree is at least two. Each triangle contributes
one incidence at each of three distinct edges.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section

theorem vertices_count {V X : Type} (U : V → Set X) (ne : ∀ v, (U v).Nonempty) :
    Nat.card (Overlap U 1) = Nat.card V := by
  let f : V → Overlap U 1 := fun v => ⟨{v},Finset.card_singleton _,by
    obtain ⟨x,hx⟩ := ne v
    exact ⟨x,fun i hi => (Finset.mem_singleton.mp hi).symm ▸ hx⟩⟩
  apply Nat.card_congr
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro a b e
    exact Finset.singleton_injective (congrArg Subtype.val e)
  intro a
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a.property.1
  exact ⟨i,Subtype.ext hi.symm⟩

theorem Skeleton.boundary_count (S : Skeleton) (dis : S.Distinct)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card) :
    2 * (S.e : ℤ) ≤ 3 * S.f := by
  have deg (i : Fin S.e) : 2 ≤ (∑ t : Fin S.f, if i ∈ S.sidesOf t then (1:ℤ) else 0) := by
    rw [Finset.sum_boole]
    obtain ⟨t,hi⟩ := faces i
    have pos : 0 < (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have parity := Nat.even_iff.mp (even i)
    omega
  have tri (t : Fin S.f) : (∑ i : Fin S.e, if i ∈ S.sidesOf t then (1:ℤ) else 0) = 3 := by
    obtain ⟨a,b,c⟩ := dis t
    have h : (S.sidesOf t).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,h]
    norm_num
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => deg i)
  rw [Finset.sum_comm] at total
  simp_rw [tri] at total
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_comm (S.e : ℤ),mul_comm (S.f : ℤ)] using total

end
end WeakSakuma.Terminal
end
