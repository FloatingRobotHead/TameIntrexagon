module
public import BoundaryCount
public import BoundaryRank

/-!
# Equality in the boundary incidence count

A positive even edge degree is at least two. If any edge has larger
degree, summing over all edges gives a strict inequality, since each
triangle contributes exactly three incidences.
-/

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton

variable (S : Skeleton) (dis : S.Distinct) (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    (sharp : 2 * (S.e : ℤ) = 3 * S.f)
include dis faces even sharp

theorem exact_pair : ∀ i, (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card = 2 := by
  let d (i : Fin S.e) := ∑ t : Fin S.f, if i ∈ S.sidesOf t then (1:ℤ) else 0
  have count (i) : d i = (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card :=
    Finset.sum_boole _ _
  have lower (i : Fin S.e) : 2 ≤ d i := by
    obtain ⟨t,hi⟩ := faces i
    have pos : 0 < (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have parity := Nat.even_iff.mp (even i)
    rw [count]
    omega
  have tri (t : Fin S.f) : (∑ i : Fin S.e, if i ∈ S.sidesOf t then (1:ℤ) else 0) = 3 := by
    obtain ⟨a,b,c⟩ := dis t
    have h : (S.sidesOf t).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,h]
    norm_num
  intro i
  by_contra bad
  have strict : 2 < d i := by
    have le := lower i
    have eq := count i
    omega
  have total := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => lower j)
    ⟨i,Finset.mem_univ _,strict⟩
  unfold d at total
  rw [Finset.sum_comm] at total
  simp_rw [tri] at total
  apply sharp.not_lt
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_comm (S.e : ℤ),mul_comm (S.f : ℤ)] using total

theorem two_faces : ∀ i, ∃ f g, f ≠ g ∧ ∀ t, i ∈ S.sidesOf t ↔ t = f ∨ t = g := by
  intro i
  obtain ⟨f,g,ne,eq⟩ := Finset.card_eq_two.mp (S.exact_pair dis faces even sharp i)
  refine ⟨f,g,ne,fun t => ?_⟩
  have h := Finset.ext_iff.mp eq t
  simpa using h

end WeakSakuma.Terminal.Skeleton
end
