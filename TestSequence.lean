module

public import ClosedHits

@[expose] public section

namespace Tame.Ray.Box
open Set
noncomputable section

/-- Start at the common upper corner and interleave dense sequences for
all the nested squares. Each test retains its square index. -/
theorem test_sequence {H : ℝ} (hH : 0 < H) :
    ∃ (lo : ℕ → ℝ) (T : ℕ → PairLevel) (a : ℕ → ℕ),
      (∀ k, 0 < lo k) ∧ (∀ k, lo k ≤ H) ∧ Antitone lo ∧
      (∀ r : ℝ, 0 < r → ∃ k, lo k ≤ r) ∧ (T 0 = fun _ => H) ∧
      (∀ n, T n ∈ levelsIn (lo (a n)) H) ∧
      (∀ k, levelsIn (lo k) H ⊆ closure (T '' {n | a n = k})) := by
  let lo (k : ℕ) := H / (k + 1 : ℝ)
  have pos (k) : 0 < lo k := by unfold lo; positivity
  have anti : Antitone lo := by
    intro i j hij
    exact div_le_div_of_nonneg_left hH.le (by positivity) (add_le_add_left (by exact_mod_cast hij) _)
  have bound (k) : lo k ≤ H := by simpa [lo] using anti (Nat.zero_le k)
  have cofinal (r : ℝ) (hr : 0 < r) : ∃ k, lo k ≤ r := by
    obtain ⟨k,hk⟩ := exists_nat_gt (H / r)
    refine ⟨k,(div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr ?_⟩
    nlinarith [(div_lt_iff₀ hr).mp hk]
  choose d hd dense _ using fun k => levels_dense_seq (lo := lo k) (hi := H)
    (fun _ _ => H) (fun _ _ => ⟨bound k,le_rfl⟩)
  let T : ℕ → PairLevel
    | 0 => fun _ => H
    | n + 1 => d n.unpair.1 n.unpair.2
  let a : ℕ → ℕ
    | 0 => 0
    | n + 1 => n.unpair.1
  refine ⟨lo,T,a,pos,bound,anti,cofinal,rfl,?_,?_⟩
  · rintro (_|n)
    · exact fun _ => ⟨bound 0,le_rfl⟩
    exact hd _ _
  intro k
  apply (dense k).trans
  apply closure_mono
  rintro _ ⟨n,rfl⟩
  exact ⟨Nat.pair k n + 1,by simp [a],by simp [T]⟩

end
end Tame.Ray.Box
