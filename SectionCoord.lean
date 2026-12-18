module

public import ArrayEnds

@[expose] public section

/-! Cutting the parameter circle away from six ordered points preserves
the ordering of the arc that does not cross the cut. -/
namespace Tame.Ray.Box
open Set

theorem section_coord_order {K : Knot} {P : Set Space} {x : ℝ} {f : Space → ℝ}
    (coords : ∀ s : ℝ, K.curve s ∈ P →
      x < f (K.curve s) ∧ f (K.curve s) < x+1 ∧
      K.curve (f (K.curve s)) = K.curve s ∧ ∃ z : ℤ, f (K.curve s) = s + z)
    {t : Fin 6 → ℝ} (hon : ∀ i, K.curve (t i) ∈ P)
    (ord : StrictMono t) (period : t 5 < t 0 + 1) :
    let r (i : Fin 6) := f (K.curve (t i))
    (r 0 < r 3 → r 0 < r 1 ∧ r 1 < r 2 ∧ r 2 < r 3) ∧
    (r 3 < r 0 → r 3 < r 4 ∧ r 4 < r 5 ∧ r 5 < r 0 ∧ (r 0 < r 1 ∨ r 1 < r 3)) := by
  intro r
  choose z hz using fun i => (coords _ (hon i)).2.2.2
  have eq (i : Fin 6) : r i = t i + z i := hz i
  have anti : Antitone z := by
    intro i j hij
    by_contra! bad
    have plus : (z i : ℝ) + 1 ≤ z j := by exact_mod_cast (show z i + 1 ≤ z j by omega)
    have lo : x < r i := (coords _ (hon i)).1
    have hi : r j < x+1 := (coords _ (hon j)).2.1
    linarith [eq i,eq j,ord.monotone hij]
  have mono {i j : Fin 6} (ij : i < j) (e : z i = z j) : r i < r j := by
    rw [eq,eq,e]
    exact add_lt_add_left (ord ij) _
  constructor
  · intro lt
    have le : z 0 ≤ z 3 := by
      by_contra! bad
      have plus : (z 3 : ℝ) + 1 ≤ z 0 := by exact_mod_cast (show z 3 + 1 ≤ z 0 by omega)
      linarith [eq 0,eq 3,ord (by decide : (3 : Fin 6) < 5)]
    have same (i : Fin 6) (hi : i ≤ 3) : z i = z 0 :=
      (anti (Fin.zero_le i)).antisymm (le.trans (anti hi))
    exact ⟨mono (by decide) (same 1 (by decide)).symm,
      mono (by decide) ((same 1 (by decide)).trans (same 2 (by decide)).symm),
      mono (by decide) ((same 2 (by decide)).trans (same 3 (by decide)).symm)⟩
  intro lt
  have drop : z 3 < z 0 := by
    by_contra! bad
    have le : (z 0 : ℝ) ≤ z 3 := by exact_mod_cast bad
    linarith [eq 0,eq 3,ord (by decide : (0 : Fin 6) < 3)]
  have one : z 0 ≤ z 5 + 1 := by
    by_contra! bad
    have le : (z 5 : ℝ) + 2 ≤ z 0 := by exact_mod_cast (show z 5 + 2 ≤ z 0 by omega)
    have lo : x < r 5 := (coords _ (hon 5)).1
    have hi : r 0 < x+1 := (coords _ (hon 0)).2.1
    linarith [eq 0,eq 5]
  have l := anti (by decide : (3 : Fin 6) ≤ 4)
  have k := anti (by decide : (4 : Fin 6) ≤ 5)
  have le : (z 5 : ℝ) + 1 ≤ z 0 := by exact_mod_cast (show z 5 + 1 ≤ z 0 by omega)
  refine ⟨mono (by decide) (by omega),mono (by decide) (by omega),by linarith [eq 5,eq 0],?_⟩
  have u := anti (by decide : (0 : Fin 6) ≤ 1)
  have v := anti (by decide : (1 : Fin 6) ≤ 3)
  by_cases e : z 0 = z 1
  · exact Or.inl (mono (by decide) e)
  exact Or.inr (mono (by decide) (by omega))

end Tame.Ray.Box
