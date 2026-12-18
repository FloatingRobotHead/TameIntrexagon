module
public import Arrangement

/-!
# Recovering the first sign face of a point

Every sign satisfied at the smallest active label is shared by the
other active terms. If the sign is strict at this first center, it
survives averaging since that center has positive weight. Thus the first
label is uniquely determined by the resulting point. For injectivity we
remove the common barycentric mass of two putative preimages. The two
remaining supports are disjoint, yet must have the same first label.
-/

@[expose] public section
namespace WeakSakuma.Arrangement
open Set Function Topology
noncomputable section

variable {J : Type} [Fintype J] (A : Arrangement J)

theorem eval_point {u : A.V → ℝ} (h : A.Coords u) (p : PlaneTest) :
    p.eval (A.point u) = ∑ i, u i * p.eval (A.center i) := by
  simp only [point,PlaneTest.eval,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,h.2.1,one_mul]

theorem first_coord {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  let S := {i : A.V | u i ≠ 0}
  have ne : S.Nonempty := by
    by_contra non
    have z (i) : u i = 0 := by
      by_contra nz
      exact non ⟨i,nz⟩
    have s := h.2.1
    simp [z] at s
  obtain ⟨i,hi,minimal⟩ := Set.Finite.exists_minimalFor (fun i : A.V => i.val) S
    (Set.toFinite S) ne
  exact ⟨i,hi,fun j hj => (h.2.2 i j hi hj).elim id (minimal hj)⟩

theorem point_label {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ A.label (A.point u) = i.val ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  obtain ⟨i,hi,first⟩ := A.first_coord h
  have pos : 0 < u i := lt_of_le_of_ne (h.1 i) hi.symm
  have le (j) (hj : u j ≠ 0) : A.label (A.center i) ⊆ A.label (A.center j) := by
    simpa only [A.center_label] using first j hj
  have up (p) (hp : 0 ≤ (A.test p).eval (A.center i)) (j) :
      0 ≤ u j * (A.test p).eval (A.center j) := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonneg (h.1 j) (((A.sub_iff).mp (le j hj)).1 p hp)
  have down (p) (hp : (A.test p).eval (A.center i) ≤ 0) (j) :
      u j * (A.test p).eval (A.center j) ≤ 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (h.1 j) (((A.sub_iff).mp (le j hj)).2 p hp)
  refine ⟨i,hi,?_,first⟩
  rw [← A.center_label i]
  apply Set.Subset.antisymm
  · apply A.sub_iff.mpr
    constructor
    · intro p hp
      by_contra! bad
      rw [A.eval_point h] at hp
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => down p bad.le j)
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg pos bad⟩).not_ge hp
    intro p hp
    by_contra! bad
    rw [A.eval_point h] at hp
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => up p bad.le j)
      ⟨i,Finset.mem_univ _,mul_pos pos bad⟩).not_ge hp
  apply A.sub_iff.mpr
  constructor
  · intro p hp
    rw [A.eval_point h]
    exact Finset.sum_nonneg fun j _ => up p hp j
  intro p hp
  rw [A.eval_point h]
  exact Finset.sum_nonpos fun j _ => down p hp j

theorem point_in_region {u : A.V → ℝ} (h : A.Coords u) : A.point u ∈ A.region := by
  obtain ⟨i,_,m,_⟩ := A.point_label h
  exact A.face_mem (i := i) m.symm.subset

theorem point_continuous : Continuous A.point :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem inj : Set.InjOn A.point A.K.points := by
  let e : ↥A.K.points → R3 := A.point ∘ Subtype.val
  have dis (z : ↥A.K.points × ↥A.K.points) (hz : z ∈ Position.separated A.K) :
      e z.1 ≠ e z.2 := by
    intro eq
    obtain ⟨i,hi,il,_⟩ := A.point_label (u := z.1.val) z.1.property
    obtain ⟨j,hj,jl,_⟩ := A.point_label (u := z.2.val) z.2.property
    have ij : i = j := Subtype.ext (il.symm.trans ((congrArg A.label eq).trans jl))
    subst j
    exact (hz i).elim hi hj
  have inject : Injective e :=
    Position.injective_of_separated (K := A.K) (q := id)
      (fun x => ⟨univ,isOpen_univ,mem_univ x,injOn_id _⟩)
      (A.point_continuous.comp continuous_subtype_val)
      (p := A.center) (fun _ => rfl) dis
  exact fun x hx y hy h => congrArg Subtype.val (inject (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)

end
end WeakSakuma.Arrangement
end
