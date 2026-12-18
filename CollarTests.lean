module
public import FiniteCells

/-!
# Separating compact sets by finitely many pairs of affine tests

For each pair of distinct points, a coordinate separates them. Place
two parallel tests strictly between their coordinates, with disjoint
closed positive half-spaces. The strict inequalities persist on product
neighborhoods, and compactness gives a finite set of test pairs.
-/

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {V : Type} [Fintype V]

private theorem opposite_tests {x y : V → ℝ} (ne : x ≠ y) :
    ∃ a b : AffineTest (V → ℝ), 0 < a.eval x ∧ 0 < b.eval y ∧
      ∀ z, 0 ≤ a.eval z → 0 ≤ b.eval z → False := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have sep : ∃ L : (V → ℝ) →ₗ[ℝ] ℝ, L y < L x := by
    rcases lt_or_gt_of_ne h with lo|hi
    · exact ⟨-(LinearMap.proj i),neg_lt_neg lo⟩
    exact ⟨LinearMap.proj i,hi⟩
  obtain ⟨L,lt⟩ := sep
  obtain ⟨c,lc,hc⟩ := exists_between lt
  obtain ⟨d,cd,hd⟩ := exists_between hc
  refine ⟨⟨L,d⟩,⟨-L,-c⟩,sub_pos.mpr hd,sub_pos.mpr (neg_lt_neg lc),?_⟩
  intro z hz hw
  have low : d ≤ L z := sub_nonneg.mp hz
  have high : -c ≤ -L z := sub_nonneg.mp hw
  exact cd.not_ge (low.trans (neg_le_neg_iff.mp high))

theorem collar_tests {M N : Set (V → ℝ)}
    (cm : IsCompact M) (cn : IsCompact N) (dis : Disjoint M N) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest (V → ℝ)),
      ∀ x ∈ M, ∀ y ∈ N, ∀ z : V → ℝ,
        (∀ j, 0 ≤ (p j).eval x → 0 ≤ (p j).eval z) →
        (∀ j, 0 ≤ (p j).eval y → 0 ≤ (p j).eval z) → False := by
  classical
  let I := {p : AffineTest (V → ℝ) × AffineTest (V → ℝ) //
    ∀ z, 0 ≤ p.1.eval z → 0 ≤ p.2.eval z → False}
  let U := fun i : I => {x | 0 < i.val.1.eval x} ×ˢ {y | 0 < i.val.2.eval y}
  have op (i) : IsOpen (U i) :=
    (isOpen_lt continuous_const i.val.1.eval_cont).prod
      (isOpen_lt continuous_const i.val.2.eval_cont)
  have cover : M ×ˢ N ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨a,b,ha,hb,h⟩ := opposite_tests (show x ≠ y from
      fun eq => Set.disjoint_left.mp dis hx (eq.symm ▸ hy))
    exact mem_iUnion.mpr ⟨⟨(a,b),h⟩,ha,hb⟩
  obtain ⟨s,small⟩ := (cm.prod cn).elim_finite_subcover U op cover
  let p : (↥s ⊕ ↥s) → AffineTest (V → ℝ) :=
    Sum.elim (fun i => i.val.val.1) (fun i => i.val.val.2)
  refine ⟨_,inferInstance,p,?_⟩
  intro x hx y hy z left right
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (small (show (x,y) ∈ M ×ˢ N from ⟨hx,hy⟩))
  have a : 0 < i.val.1.eval x := h.1
  have b : 0 < i.val.2.eval y := h.2
  exact i.property z (left (.inl ⟨i,hi⟩) a.le) (right (.inr ⟨i,hi⟩) b.le)

end
end WeakSakuma
end
