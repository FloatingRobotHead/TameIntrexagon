module

public import Tame.LineFamily

@[expose] public section

/-!
# Separate the four positions on an alternating secant

An ordered lift to a single period gives independent neighborhoods of the
parameters. Intersecting these with open height bands preserves both orders
under arbitrary independent choices of a point in each neighborhood.
-/
namespace Tame.Directions
open Set Topology Filter
open scoped RealInnerProductSpace

private theorem period_boxes {a b c d : ℝ} (ord : a < b ∧ b < c ∧ c < d ∧ d < a+1) :
    ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 b, ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 d,
      ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
        A < B ∧ B < C ∧ C < D ∧ D < A+1 := by
  obtain ⟨p, ap, pb⟩ := exists_between ord.1
  obtain ⟨q, bq, qc⟩ := exists_between ord.2.1
  obtain ⟨r, cr, rd⟩ := exists_between ord.2.2.1
  obtain ⟨s, ds, sa⟩ := exists_between ord.2.2.2
  refine ⟨_, Ioo_mem_nhds (sub_lt_iff_lt_add.mpr sa) ap, _, Ioo_mem_nhds pb bq,
    _, Ioo_mem_nhds qc cr, _, Ioo_mem_nhds rd ds, ?_⟩
  intro A ha B hb C hc D hd
  exact ⟨ha.2.trans hb.1, hb.2.trans hc.1, hc.2.trans hd.1,
    hd.2.trans (sub_lt_iff_lt_add.mp ha.1)⟩

private theorem alternating_boxes {a b c d : ℝ}
    (ord : (a < b ∧ b < c ∧ c < d ∧ d < a+1) ∨ (a < d ∧ d < c ∧ c < b ∧ b < a+1)) :
    ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 b, ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 d,
      ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
        (A < B ∧ B < C ∧ C < D ∧ D < A+1) ∨
        (A < D ∧ D < C ∧ C < B ∧ B < A+1) := by
  rcases ord with h | h
  · obtain ⟨IA, ha, IB, hb, IC, hc, ID, hd, H⟩ := period_boxes h
    exact ⟨IA, ha, IB, hb, IC, hc, ID, hd,
      fun A i B j C k D l => Or.inl (H A i B j C k D l)⟩
  · obtain ⟨IA, ha, ID, hd, IC, hc, IB, hb, H⟩ := period_boxes h
    exact ⟨IA, ha, IB, hb, IC, hc, ID, hd,
      fun A i B j C k D l => Or.inr (H A i D l C k B j)⟩

/-- A single linear functional separates the points in line order A,C,B,D.
The time neighborhoods keep their original cyclic order in either orientation. -/
theorem separated_bands {K : Knot} {a b c d : ℝ}
    (line : ∃ u v : ℝ, 0 < u ∧ u < v ∧
      K.curve b = K.curve c + u • (K.curve c - K.curve a) ∧
      K.curve d = K.curve c + v • (K.curve c - K.curve a))
    (ord : (a < b ∧ b < c ∧ c < d ∧ d < a+1) ∨ (a < d ∧ d < c ∧ c < b ∧ b < a+1)) :
    ∃ L : Space →ₗ[ℝ] ℝ, ∃ l m n : ℝ, l < m ∧ m < n ∧
      ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 b, ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 d,
        (∀ A ∈ IA, L (K.curve A) < l) ∧
        (∀ C ∈ IC, l < L (K.curve C) ∧ L (K.curve C) < m) ∧
        (∀ B ∈ IB, m < L (K.curve B) ∧ L (K.curve B) < n) ∧
        (∀ D ∈ ID, n < L (K.curve D)) ∧
        (∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
          (A < B ∧ B < C ∧ C < D ∧ D < A+1) ∨
          (A < D ∧ D < C ∧ C < B ∧ B < A+1)) := by
  obtain ⟨u, v, hu, huv, eb, ed⟩ := line
  have ac : a < c ∧ c < a+1 := by
    rcases ord with h | h <;> exact ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩
  let L := innerₗ Space (K.curve c - K.curve a)
  have pos : 0 < L (K.curve c - K.curve a) :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (Ray.knot_distinct K ac.1 ac.2).symm)
  have hac : L (K.curve a) < L (K.curve c) := by
    rw [← sub_pos, ← map_sub]
    exact pos
  have hcb : L (K.curve c) < L (K.curve b) := by
    rw [eb, map_add, map_smul, smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos hu pos)
  have hbd : L (K.curve b) < L (K.curve d) := by
    rw [eb, ed, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right huv pos) _
  obtain ⟨l, al, lc⟩ := exists_between hac
  obtain ⟨m, cm, mb⟩ := exists_between hcb
  obtain ⟨n, bn, nd⟩ := exists_between hbd
  obtain ⟨IA, ha, IB, hb, IC, hc, ID, hd, order⟩ := alternating_boxes ord
  have cf : Continuous (fun t => L (K.curve t)) := by
    change Continuous (fun t => ⟪K.curve c - K.curve a, K.curve t⟫)
    exact continuous_const.inner K.continuous
  refine ⟨L, l, m, n, lc.trans cm, mb.trans bn,
    _, inter_mem ha (cf.continuousAt.preimage_mem_nhds (Iio_mem_nhds al)),
    _, inter_mem hb (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds mb bn)),
    _, inter_mem hc (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds lc cm)),
    _, inter_mem hd (cf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds nd)),
    fun _ i => i.2, fun _ k => k.2, fun _ j => j.2, fun _ l => l.2, ?_⟩
  exact fun A i B j C k D r => order A i.1 B j.1 C k.1 D r.1

end Tame.Directions
