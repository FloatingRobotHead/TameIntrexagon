module

public import SlopeIntervals

@[expose] public section

/-!
# An initial direction outside a countable exception set

If all upper slopes were exceptional, two omitted slopes would bound
a sector that is both open and closed. The nonvanishing assumption
excludes its vertex. An entire connected component would then lie
inside the upper half-plane and have a single slope.
-/
namespace Tame.Directions

open Set

/-- A preconnected subset of a countable set of reals is a singleton or empty. -/
theorem subsingleton_of_countable {S : Set ℝ} (hs : IsPreconnected S) (hc : S.Countable) :
    S.Subsingleton := by
  have le {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : a ≤ b := by
    by_contra! lt
    obtain ⟨r, lo, hi, hr⟩ := avoid_countable lt hc
    exact hr (hs.ordConnected.out hb ha ⟨lo.le, hi.le⟩)
  exact fun _ ha _ hb => le_antisymm (le ha hb) (le hb ha)

variable {X : Type*} [TopologicalSpace X]

/-- If no component lies in a single line through the origin, the upper
half-plane, when visited, sees more than countably many slopes. -/
theorem exists_slope (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (nz : ∀ z, y z = 0 → x z ≠ 0)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (posY : ∃ z, 0 < y z) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ e, 0 < y e ∧ x e / y e ∉ Bad := by
  by_contra! all
  obtain ⟨t, ht⟩ := posY
  obtain ⟨l, _, hl, lgood⟩ := avoid_countable (sub_one_lt (x t / y t)) bad
  obtain ⟨r, hr, _, rgood⟩ := avoid_countable (lt_add_one (x t / y t)) bad
  let U := {z | 0 < y z ∧ l * y z < x z ∧ x z < r * y z}
  have cl : IsClosed U := by
    have eq : U = {z | 0 ≤ y z ∧ l * y z ≤ x z ∧ x z ≤ r * y z} := by
      ext z
      refine ⟨fun ⟨h, a, b⟩ => ⟨h.le, a.le, b.le⟩, ?_⟩
      rintro ⟨h, a, b⟩
      have hp := h.lt_of_ne (fun e => nz z e.symm (by
        rw [← e, mul_zero] at a b
        exact le_antisymm b a))
      have notAt {m : ℝ} (hm : m ∉ Bad) : x z ≠ m * y z := by
        intro e
        exact hm ((div_eq_iff hp.ne').mpr e ▸ all z hp)
      exact ⟨hp, a.lt_of_ne (notAt lgood).symm, b.lt_of_ne (notAt rgood)⟩
    rw [eq]
    exact (isClosed_le continuous_const cy).inter
      ((isClosed_le (continuous_const.mul cy) cx).inter (isClosed_le cx (continuous_const.mul cy)))
  have both : IsClopen U := by
    refine ⟨cl, ?_⟩
    simpa only [U, Set.setOf_and, Pi.mul_apply] using
      (isOpen_lt (continuous_const (y := (0 : ℝ))) cy).inter
        ((isOpen_lt ((continuous_const (y := l)).mul cy) cx).inter
          (isOpen_lt cx ((continuous_const (y := r)).mul cy)))
  have mem : t ∈ U := ⟨ht, (lt_div_iff₀ ht).mp hl, (div_lt_iff₀ ht).mp hr⟩
  have pos (z) (hz : z ∈ connectedComponent t) : 0 < y z :=
    (both.connectedComponent_subset mem hz).1
  have cont : ContinuousOn (fun z => x z / y z) (connectedComponent t) :=
    cx.continuousOn.div cy.continuousOn (fun z hz => (pos z hz).ne')
  have one := subsingleton_of_countable (isPreconnected_connectedComponent.image _ cont)
    (bad.mono (image_subset_iff.mpr fun z hz => all z (pos z hz)))
  obtain ⟨z, hz, diff⟩ := varies t (x t / y t)
  exact diff ((div_eq_iff (pos z hz).ne').mp
    (one ⟨z, hz, rfl⟩ ⟨t, mem_connectedComponent, rfl⟩))

end Tame.Directions
