module

public import OrderedHex

@[expose] public section

/-!
# Marker order on one lifted turn

Either orientation of a strictly ordered six-tuple is stable under small
independent changes of its entries. Moving the initial time back one
period brings the reverse order into the existing cyclic reading lemma.
-/

namespace Tame.Triangle
open Filter Topology

def MarkerOrder (e i j f g t : ℝ) : Prop :=
  (e < i ∧ i < j ∧ j < f ∧ f < g ∧ g < t ∧ t < e+1) ∨
  (t < g ∧ g < f ∧ f < j ∧ j < i ∧ i < e ∧ e < t+1)

variable {e i j f g t : ℝ}

theorem MarkerOrder.stable (h : MarkerOrder e i j f g t) :
    ∀ᶠ p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 (e,i,j,f,g,t),
      MarkerOrder p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have op : IsOpen {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
      MarkerOrder p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2} := by
    unfold MarkerOrder
    simp only [Set.setOf_or,Set.setOf_and]
    apply IsOpen.union <;> repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> fun_prop
  exact op.mem_nhds h

theorem read_marker {K : Knot} (ord : MarkerOrder e i j f g t)
    (hex : TrefoilHexagon ![K.curve e,K.curve i,K.curve j,K.curve f,K.curve g,K.curve t]) :
    HasTrefoilHexagon K := by
  rcases ord with h | ⟨tg,gf,fj,ji,ie,et⟩
  · exact Directions.ordered_hex (Or.inl h) hex
  · have per : K.curve (e-1) = K.curve e := by
      simpa only [sub_add_cancel] using (K.periodic (e-1)).symm
    rw [← per] at hex
    exact Directions.ordered_hex (Or.inr ⟨sub_lt_iff_lt_add.mpr et,tg,gf,fj,ji,
      by simpa only [sub_add_cancel] using ie⟩) hex

end Tame.Triangle
