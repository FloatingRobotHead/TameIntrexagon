module

public import Tame.KnotRay
public import Tame.Displacement

@[expose] public section

/-!
# Equal chord endpoints and period transport

The initial parameter may be represented by 0 or 1. The relative chord
gap, progress and all signs of the original curve agree in either case.
-/
namespace Tame.Ray
open Set Filter Topology Displacement
noncomputable section
variable {K : Knot} {τ : ℝ}

theorem splice_shift {x y : ℝ} (e : K.curve x = K.curve y) (r : ℝ) :
    K.curve (x+r) = K.curve (y+r) := by
  have eq : Int.fract x = Int.fract y :=
    K.embedded ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      ((knot_fract K x).trans (e.trans (knot_fract K y).symm))
  have base (u : ℝ) : K.curve (Int.fract u + r) = K.curve (u+r) := by
    rw [Int.fract, sub_add_eq_add_sub]
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := u+r) ⌊u⌋
  rw [← base x,← base y,eq]

theorem splice_sign {x y : ℝ} (e : K.curve x = K.curve y) (g : Space → ℝ) :
    upAt (fun u => g (K.curve u)) x ↔ upAt (fun u => g (K.curve u)) y := by
  have move {a b : ℝ} (eq : K.curve a = K.curve b)
      (h : upAt (fun u => g (K.curve u)) a) : upAt (fun u => g (K.curve u)) b := by
    have lim : Tendsto (fun u => b + (u-a)) (𝓝 a) (𝓝 b) := by
      simpa only [sub_self,add_zero] using
        (continuous_const.add (continuous_id.sub continuous_const)).tendsto
          (f := fun u : ℝ => b + (u-a)) a
    apply mem_closure_iff_frequently.mpr
    intro bad
    obtain ⟨u,pos,neg⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
      (lim.eventually bad)).exists
    apply neg
    change 0 < g (K.curve (b + (u-a)))
    rw [← splice_shift eq,add_sub_cancel]
    exact pos
  exact ⟨move e,move e.symm⟩

theorem splice_chord {z w : Base τ} (ht : 0 < τ)
    (h₁ : first K z = first K w) (h₂ : second K z = second K w) :
    z.2.val = w.2.val ∧
    (∀ t : Time, travel K (z,t) = travel K (w,t)) ∧
    (∀ r, progress (range K.curve) (secant K) z r =
      progress (range K.curve) (secant K) w r) := by
  have eq : K.curve (z.1.val + z.2.val) = K.curve (z.1.val + w.2.val) :=
    h₂.trans (splice_shift h₁ w.2.val).symm
  refine ⟨?_,fun t => splice_shift h₁ t.val,?_⟩
  · rcases lt_trichotomy z.2.val w.2.val with lt|he|gt
    · exact False.elim (knot_distinct K (add_lt_add_right lt z.1.val)
        (by linarith [z.2.property.1,w.2.property.2]) eq)
    · exact he
    exact False.elim (knot_distinct K (add_lt_add_right gt z.1.val)
      (by linarith [z.2.property.2,w.2.property.1]) eq.symm)
  intro r
  simp only [progress,secant,direction,h₁,h₂]

end
end Tame.Ray
