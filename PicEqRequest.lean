module

public import PicEqBounds

@[expose] public section

/-!
# Applying the exponential requests to a universal component

Choose the rate before the two multipliers. The continuous multipliers
may use all four frame positions and the station of their own ray.
The sign argument uses the special case of a common constant multiplier.
-/
namespace Tame.Ray.Box.ConeTest
open Set Split Filter Topology
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem separated_station_order (hs : 0 < D.σ) (z : D.S) :
    ∃ rev : Bool, D.value rev z.val < D.value (!rev) z.val ∧
      (if rev then D.value true z.val + D.σ ≤ D.value false z.val
       else D.value false z.val + D.σ ≤ D.value true z.val) := by
  have sep : D.σ ≤ |D.value false z.val - D.value true z.val| := z.property.2.2.1
  rcases le_total (D.value false z.val) (D.value true z.val) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
    refine ⟨false,?_,?_⟩ <;> simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte] <;>
      linarith only [hs,sep]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
    refine ⟨true,?_,?_⟩ <;> simp only [Bool.not_true,↓reduceIte] <;> linarith only [hs,sep]

theorem axis_fields (reg : D.Regular) (hs : 0 < D.σ) {P : Set Space}
    {E : PlaneEquation P} {b : D.B} (univ : D.Universal b P E) :
    ∀ᶠ N : ℝ in atTop,
    ∀ f : Bool → ↥(connectedComponent b) × Station K → ℝ, (∀ i, Continuous (f i)) →
    ∃ z : D.S, ∃ hb : D.base z ∈ connectedComponent b, ∃ rev : Bool,
      let x := decay N (D.value false z.val)
      let y := decay N (D.value true z.val)
      D.value rev z.val < D.value (!rev) z.val ∧ NearAxis (D.unsigned z.val) rev x y ∧
      D.cone E.H E.d z.val (f false (⟨D.base z,hb⟩,D.stationOf false z) * x,
                            f true (⟨D.base z,hb⟩,D.stationOf true z) * y) := by
  filter_upwards [D.decay_uniform reg hs] with N good f cf
  obtain ⟨z,hb,eq⟩ :=
    univ.2 (fun i q => f i q * decay N q.2.val)
      (fun i => (cf i).mul ((decay_cont N).comp continuous_snd.subtype_val))
  obtain ⟨rev,lt,sep⟩ := D.separated_station_order hs z
  exact ⟨z,hb,rev,lt,good z (D.value false z.val) (D.value true z.val) rev sep,eq⟩

theorem near_axis (reg : D.Regular) (hs : 0 < D.σ) {P : Set Space}
    {E : PlaneEquation P} {b : D.B} (univ : D.Universal b P E) (a : ℝ) :
    ∃ z : D.S, D.base z ∈ connectedComponent b ∧ ∃ (rev : Bool) (x y : ℝ),
      D.value rev z.val < D.value (!rev) z.val ∧ NearAxis (D.unsigned z.val) rev x y ∧
      D.cone E.H E.d z.val (a*x,a*y) := by
  obtain ⟨N,reach⟩ := (D.axis_fields reg hs univ).exists
  obtain ⟨z,hb,rev,lt,axis,cone⟩ := reach (fun _ _ => a) (fun _ => continuous_const)
  exact ⟨z,hb,rev,_,_,lt,axis,cone⟩

end
end Tame.Ray.Box.ConeTest
