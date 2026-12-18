module
public import Statement

/-!
# Coordinates on one side of a vertex of a simplicial circle

On a connected piece of the open star missing the vertex, the other
positive coordinate is constant in index. For a fixed second index,
positivity and strict deficit of the sum of the two coordinates give
an open separation if the index changes.
-/

@[expose] public section
namespace WeakSakuma
open Set Function

theorem circle_coords {V : Type} [Fintype V] (u : T → V → ℝ)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2) {t : T} {i j : V}
    (ne : j ≠ i) (hi : 0 < u t i) (hj : 0 < u t j) :
    u t j = 1 - u t i ∧ ∀ k, k ≠ i → k ≠ j → u t k = 0 := by
  have zero (k : V) (ki : k ≠ i) (kj : k ≠ j) : u t k = 0 := by
    by_contra nk
    have inc : ({k,i,j} : Set V) ⊆ {l | u t l ≠ 0} := by
      rintro l (rfl | rfl | rfl)
      · exact nk
      · exact hi.ne'
      exact hj.ne'
    have le := (Set.ncard_le_ncard inc).trans (small t)
    rw [Set.ncard_insert_of_notMem (by simp [ki,kj]),Set.ncard_pair ne.symm] at le
    norm_num at le
  have eq := total t
  rw [Fintype.sum_eq_add i j ne.symm (fun k h => zero k h.1 h.2)] at eq
  exact ⟨by linarith,zero⟩

theorem circle_side {V : Type} [Fintype V] (u : T → V → ℝ)
    (cu : Continuous u) (inj : Injective u) (nn : ∀ s i, 0 ≤ u s i)
    (total : ∀ s, ∑ i, u s i = 1)
    (small : ∀ s, ({i | u s i ≠ 0} : Set V).ncard ≤ 2)
    (i : V) (s : T) (one : u s i = 1) {U : Set T} (conn : IsPreconnected U)
    (ne : U.Nonempty) (off : s ∉ U) (pos : ∀ t ∈ U, 0 < u t i) :
    ∃ j, j ≠ i ∧ ∀ t ∈ U, 0 < u t j := by
  have zero (k : V) (ki : k ≠ i) : u s k = 0 := by
    by_contra nz
    have p := lt_of_le_of_ne (nn s k) (Ne.symm nz)
    have q : 0 < u s i := by rw [one]; exact one_pos
    have eq := (circle_coords u total small ki q p).1
    linarith
  have other (t) (ht : t ∈ U) : ∃ j, j ≠ i ∧ 0 < u t j := by
    by_contra! no
    have z (k : V) (ki : k ≠ i) : u t k = 0 := (no k ki).antisymm (nn t k)
    have e : t = s := by
      apply inj
      funext k
      by_cases ki : k = i
      · subst k
        rw [one,← Fintype.sum_eq_single i z,total t]
      rw [z k ki,zero k ki]
    exact off (e ▸ ht)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨j,ji,hj⟩ := other a ha
  refine ⟨j,ji,?_⟩
  let P := {t | 0 < u t j}
  let Q := {t | u t i + u t j < 1}
  have c (k : V) : Continuous fun t => u t k := (continuous_apply k).comp cu
  have op : IsOpen P := isOpen_lt continuous_const (c j)
  have oq : IsOpen Q := isOpen_lt ((c i).add (c j)) continuous_const
  have cov : U ⊆ P ∪ Q := by
    intro t ht
    by_cases h : 0 < u t j
    · exact Or.inl h
    obtain ⟨k,ki,hk⟩ := other t ht
    have eq := (circle_coords u total small ki (pos t ht) hk).1
    exact Or.inr (show u t i + u t j < 1 from by linarith [le_of_not_gt h])
  intro t ht
  by_contra n
  have q : t ∈ Q := (cov ht).resolve_left n
  obtain ⟨v,hv,hp,hq⟩ := conn P Q op oq cov ⟨a,ha,hj⟩ ⟨t,ht,q⟩
  have eq := (circle_coords u total small ji (pos v hv) hp).1
  change u v i + u v j < 1 at hq
  linarith

end WeakSakuma
end
