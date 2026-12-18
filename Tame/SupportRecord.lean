module

public import Tame.Departure

@[expose] public section

/-!
# Three local supporting contacts of a rank-two plane

The one-sided contacts include any points having whole neighborhoods in
the plane. Each selected contact may use either weak side independently.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def AtMostTwoSided : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    R.TwoSided i → R.TwoSided j → R.TwoSided k → False

/-- At a contact missing one sign, the entire nearby curve lies in a
closed half-space. This uses the neighborhood filter, with no regularity
or isolation of the zeros. -/
theorem weak_side (r : Fin 6) (h : ¬ R.TwoSided (cyclicIndex r)) :
    (∀ᶠ u in 𝓝 (R.t r), R.a ≤ R.H (K.curve u)) ∨
    (∀ᶠ u in 𝓝 (R.t r), R.H (K.curve u) ≤ R.a) := by
  have offers {s : ℝ} (hs : R.Occurs r s) : R.Offers (cyclicIndex r) s := by
    intro j e
    rwa [cyclicIndex_bijective.1 e]
  by_cases hp : R.Occurs r 1
  · have hn : ¬ R.Occurs r (-1) := fun hn => h ⟨offers hp, offers hn⟩
    left
    filter_upwards [not_frequently.mp hn] with u hu
    simpa only [mul_neg_one, not_lt, neg_nonpos, sub_nonneg] using hu
  · right
    filter_upwards [not_frequently.mp hp] with u hu
    simpa only [mul_one, not_lt, sub_nonpos] using hu

/-- Of four one-sided vertices, three span the plane. If the first
three are collinear, exchange the third with the fourth. -/
theorem supporting_triple (exchange : R.SpanExchange) (few : R.AtMostTwoSided) :
    ∃ i j k, ¬ R.TwoSided i ∧ ¬ R.TwoSided j ∧ ¬ R.TwoSided k ∧
      Transverse R.P R.n i j k := by
  classical
  let S := Finset.univ.filter R.TwoSided
  have mem (i) : i ∈ S ↔ R.TwoSided i := by simp [S]
  have card : S.card ≤ 2 := by
    by_contra! gt
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp gt
    exact few i j k ij ik jk ((mem _).mp hi) ((mem _).mp hj) ((mem _).mp hk)
  have four : 3 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := Finset.three_lt_card.mp four
  simp only [Finset.mem_compl, mem] at hi hj hk hl
  by_cases span : Transverse R.P R.n i j k
  · exact ⟨i,j,k,hi,hj,hk,span⟩
  exact ⟨i,j,l,hi,hj,hl,exchange i j k l ij ik il jk jl kl span⟩

/-- The record plane satisfies the three-contact criterion used to
count the possible planes. The three times are in traversal coordinates. -/
theorem support_plane (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    (rank : R.RankTwo) (few : R.AtMostTwoSided) :
    ∃ (H : Space →L[ℝ] ℝ) (a : ℝ) (t : Fin 3 → ℝ) (n : Space),
      {x | R.H x = R.a} = {x | H x = a} ∧ H n = 1 ∧
      Submodule.span ℝ {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} = ⊤ ∧
      (∀ i, H (K.curve (t i)) = a) ∧
      ∀ i, (∀ᶠ u in 𝓝 (t i), a ≤ H (K.curve u)) ∨
           (∀ᶠ u in 𝓝 (t i), H (K.curve u) ≤ a) := by
  obtain ⟨i,j,k,hi,hj,hk,span⟩ := R.supporting_triple (R.spanExchange hb hd sec rank) few
  obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 i
  obtain ⟨s,rfl⟩ := cyclicIndex_bijective.2 j
  obtain ⟨q,rfl⟩ := cyclicIndex_bijective.2 k
  let order : Fin 3 → Fin 6 := ![r,s,q]
  refine ⟨⟨R.H, R.H.continuous_of_finiteDimensional⟩, R.a, R.t ∘ order, R.n,
    rfl, R.unit, ?_, ?_, ?_⟩
  · unfold Transverse at span
    simp only [R.at_time] at span
    exact span
  · intro i
    change R.H (K.curve (R.t (order i))) = R.a
    rw [← R.at_time]
    exact R.plane _
  · intro i
    apply R.weak_side (order i)
    fin_cases i
    · exact hi
    · exact hj
    · exact hk

end
end Tame.Lift.Record
