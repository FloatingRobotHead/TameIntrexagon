module

public import Brackets

@[expose] public section

/-!
# Ordering two opposite brackets

Each bracket keeps its sign on the closed interval joining its witnesses.
The two intervals are disjoint, so changing the sign of the first
coordinate lets us put them in either prescribed traversal order.
-/
namespace Tame.Directions
open Set

theorem order_brackets {a b : ℝ} {g h : ℝ → ℝ}
    (bp : Bracket (Icc a b) g h) (bn : Bracket (Icc a b) (fun s => -g s) h)
    (asc : Bool) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ w₁ w₂ z₁ z₂ : ℝ,
      Icc w₁ w₂ ⊆ Icc a b ∧ Icc z₁ z₂ ⊆ Icc a b ∧
      (∀ w ∈ Icc w₁ w₂, ∀ z ∈ Icc z₁ z₂, if asc then w < z else z < w) ∧
      Bracket (Icc w₁ w₂) (fun t => -(e*g t)) h ∧
      Bracket (Icc z₁ z₂) (fun t => e*g t) h := by
  obtain ⟨p, hp, q, hq, gp, lp, hq'⟩ := bp
  obtain ⟨u, hu, v, hv, gn, lu, hv'⟩ := bn
  have pos : Bracket (uIcc p q) g h :=
    ⟨p, left_mem_uIcc, q, right_mem_uIcc, gp, lp, hq'⟩
  have neg : Bracket (uIcc u v) (fun s => -g s) h :=
    ⟨u, left_mem_uIcc, v, right_mem_uIcc, gn, lu, hv'⟩
  have apart (t : ℝ) (ht : t ∈ uIcc p q) (ht' : t ∈ uIcc u v) : False :=
    (gp t ht).asymm (neg_pos.mp (gn t ht'))
  have ord : p ⊔ q < u ⊓ v ∨ u ⊔ v < p ⊓ q := by
    rcases le_total (p ⊓ q) (u ⊓ v) with hle | hle
    · exact Or.inl (lt_of_not_ge fun h => apart _ ⟨hle, h⟩ ⟨le_rfl, inf_le_sup⟩)
    · exact Or.inr (lt_of_not_ge fun h => apart _ ⟨le_rfl, inf_le_sup⟩ ⟨hle, h⟩)
  have first : (∀ s ∈ uIcc p q, ∀ t ∈ uIcc u v, if asc then s < t else t < s) ∨
      (∀ s ∈ uIcc u v, ∀ t ∈ uIcc p q, if asc then s < t else t < s) := by
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases ord with h | h
      · exact Or.inr fun _ hs _ ht => ht.2.trans_lt (h.trans_le hs.1)
      · exact Or.inl fun _ hs _ ht => ht.2.trans_lt (h.trans_le hs.1)
    · rcases ord with h | h
      · exact Or.inl fun _ hs _ ht => hs.2.trans_lt (h.trans_le ht.1)
      · exact Or.inr fun _ hs _ ht => hs.2.trans_lt (h.trans_le ht.1)
  rcases first with h | h
  · refine ⟨-1, Or.inr rfl, p ⊓ q, p ⊔ q, u ⊓ v, u ⊔ v,
      uIcc_subset_Icc hp hq, uIcc_subset_Icc hu hv, h, ?_⟩
    simpa only [neg_one_mul, neg_neg, uIcc] using And.intro pos neg
  · refine ⟨1, Or.inl rfl, u ⊓ v, u ⊔ v, p ⊓ q, p ⊔ q,
      uIcc_subset_Icc hu hv, uIcc_subset_Icc hp hq, h, ?_⟩
    simpa only [one_mul, uIcc] using And.intro neg pos

end Tame.Directions
