module

public import ConeReduction
public import PlanarReduction

@[expose] public section

/-!
# Choosing a height direction for the two active contacts

After deleting the repeated front point, positions 2 and 3 are the
rear frame. Their simultaneous activity is ruled out by trimming.
If position 1 is active, choose its side to be negative. Otherwise
orient the height so that the two remaining signs give a paired test.
-/

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

theorem not_rear_pair_opposite
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) :
    ¬ (c.i = 2 ∧ c.j = 3) := by
  rintro ⟨ei,ej⟩
  obtain ⟨k,hk⟩ := ht.exists
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  rw [ei] at si
  rw [ej] at sj
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact (hk _ inside).2.2
    ⟨side_active (listed_closed A.pin.listed) E (on 3) sj,
     side_active (listed_closed A.pin.listed) E (on 4) si⟩

end Tame.Ray.Box.ScaleArray.Cluster

namespace Tame.Triangle
open Filter Topology
variable {h : ℝ → ℝ} {d : ℝ} {p : Fin 5 → ℝ} {i j : Fin 5} {a : ℝ}

private def first_side (i j : Fin 5) : Prop :=
  i = 1 ∨ ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 4)) ∨ (i = 0 ∧ j = 4)

private theorem either_first :
    ∀ i j : Fin 5, i ≠ j → ¬ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
      first_side i j ∨ first_side j i := by
  unfold first_side
  decide

private def classified (h : ℝ → ℝ) (d : ℝ) (p : Fin 5 → ℝ) (i j : Fin 5) (r : ℝ) :=
  (i ≠ 1 ∧ j ≠ 1 ∧ Paired (fun x => r * h x) (r*d) (p 0) (p 2) (p 3) (p 4)) ∨
    ((i = 1 ∨ j = 1) ∧ (∃ᶠ x in 𝓝 (p 1), r * h x < r*d) ∧
    Partner false (fun x => r*h x) (r*d) (p 0) (p 2) (p 3) (p 4))

private theorem ordered_pair (ha : a ≠ 0) (ne : i ≠ j) (first : first_side i j)
    (hi : ∃ᶠ x in 𝓝 (p i), 0 < a * (if i = 2 ∨ i = 3 then 1 else -1) * (h x - d))
    (hj : ∃ᶠ x in 𝓝 (p j), 0 < -a * (if j = 2 ∨ j = 3 then 1 else -1) * (h x - d)) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ classified h d p i j r := by
  obtain ⟨r,sg,pos⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ 0 < r*a := by
    rcases ha.lt_or_gt with neg|pos
    · exact ⟨-1,.inr rfl,by simpa⟩
    exact ⟨1,.inl rfl,by simpa⟩
  let U (k : Fin 5) := ∃ᶠ x in 𝓝 (p k), r*d < r*h x
  let V (k : Fin 5) := ∃ᶠ x in 𝓝 (p k), r*h x < r*d
  have up {k : Fin 5} (e : ∃ᶠ x in 𝓝 (p k), 0 < a * (h x - d)) : U k := by
    apply e.mono
    intro x hx
    change r*d < r*h x
    apply sub_pos.mp
    rw [← mul_sub]
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    convert mul_pos pos hx using 1
    ring
  have down {k : Fin 5} (e : ∃ᶠ x in 𝓝 (p k), 0 < -a * (h x - d)) : V k := by
    apply e.mono
    intro x hx
    change r*h x < r*d
    apply sub_pos.mp
    rw [← mul_sub]
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    convert mul_pos pos hx using 1
    ring
  have left : if i = 2 ∨ i = 3 then U i else V i := by
    split_ifs at hi ⊢
    · exact up (by simpa using hi)
    exact down (by simpa using hi)
  have right : if j = 2 ∨ j = 3 then V j else U j := by
    split_ifs at hj ⊢
    · exact down (by simpa using hj)
    exact up (by simpa using hj)
  refine ⟨r,sg,?_⟩
  rcases first with rfl | ⟨front,back⟩ | ⟨rfl,rfl⟩
  · refine .inr ⟨.inl rfl,by simpa using left,?_⟩
    change U 0 ∨ V 2 ∨ V 3 ∨ U 4
    fin_cases j <;> simp_all
  · refine .inl ⟨by rcases front with rfl|rfl <;> decide,
      by rcases back with rfl|rfl <;> decide,.inl ⟨?_,?_⟩⟩
    · rw [if_pos front] at left
      rcases front with rfl|rfl
      · exact .inl left
      exact .inr left
    rcases back with rfl|rfl
    · exact .inl (by simpa [U] using right)
    exact .inr (by simpa [U] using right)
  exact .inl ⟨by decide,by decide,.inr ⟨by simpa [V] using left,by simpa [U] using right⟩⟩

theorem pair_classify (ha : a ≠ 0) (ne : i ≠ j)
    (rear : ¬ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)))
    (hi : ∃ᶠ x in 𝓝 (p i), 0 < a * (if i = 2 ∨ i = 3 then 1 else -1) * (h x - d))
    (hj : ∃ᶠ x in 𝓝 (p j), 0 < -a * (if j = 2 ∨ j = 3 then 1 else -1) * (h x - d)) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      ((i ≠ 1 ∧ j ≠ 1 ∧ Paired (fun x => r * h x) (r*d) (p 0) (p 2) (p 3) (p 4)) ∨
      ((i = 1 ∨ j = 1) ∧ (∃ᶠ x in 𝓝 (p 1), r * h x < r*d) ∧
        Partner false (fun x => r*h x) (r*d) (p 0) (p 2) (p 3) (p 4))) := by
  rcases either_first i j ne rear with first|first
  · exact ordered_pair ha ne first hi hj
  obtain ⟨r,sg,h⟩ := ordered_pair (neg_ne_zero.mpr ha) ne.symm first hj (by rwa [neg_neg])
  refine ⟨r,sg,?_⟩
  rcases h with ⟨j1,i1,data⟩|⟨eq,data⟩
  · exact .inl ⟨i1,j1,data⟩
  exact .inr ⟨eq.symm,data⟩

end Tame.Triangle
