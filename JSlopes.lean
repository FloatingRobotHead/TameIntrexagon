module

public import SweepFlatAll

@[expose] public section

/-!
# Coordinates for sliding a contact inside the rear component

The limiting middle and last stations are strictly separated on the
positive side of P. The late anchors stay left of a fixed negative
station, and the moving middle contact lies strictly above the line
from P to the last contact, whose slope tends to zero from above.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.j_slopes (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    {l X : Space →ₗ[ℝ] ℝ} (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < area l X (longitudinal r.A r.W r.Z p) (transverse r.W r.Z rev)) :
    ∃ (D T : ℝ) (t b : ℕ → ℝ), D < 0 ∧ Tendsto t atTop (𝓝 T) ∧ Tendsto b atTop (𝓝 0) ∧
      0 < l (K.curve (u 1)-P) ∧ l (K.curve (u 1)-P) < T ∧ X (K.curve (u 1)-P) = 0 ∧
      ∀ᶠ i in atTop, 0 < b i ∧ b i * l (K.curve (v i 1)-P) < X (K.curve (v i 1)-P) ∧
        l (K.curve (v i 0)-P) ≤ D ∧ X (K.curve (v i 0)-P) = 0 ∧
        l (K.curve (v i 4)-P) = t i ∧ X (K.curve (v i 4)-P) = b i*t i := by
  let U := longitudinal r.A r.W r.Z p
  have lim : P = r.A + r.a • U := r.fixed_position c.fixed
  have axis (j : ℝ) : X (r.A + j • U - P) = 0 := by
    change X U = 0 at ax
    rw [lim]
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ax,mul_zero,add_zero,sub_self]
  have e₁ : K.curve (u 1) = r.A + r.v • U := tendsto_nhds_unique
    ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1))
    ((r.tracks.middle_hit.comp c.mono.tendsto_atTop).congr (fun i => (c.q i).symm))
  have station : l (K.curve (u 1)-P) = (r.v-r.a)*l U := by
    rw [e₁,lim]
    simp only [map_sub,map_add,map_smul,smul_eq_mul]
    ring
  let T := (r.g-r.a)*l U
  let t := fun i => l ((z (r.φ (ψ i))).G - P)
  let b := fun i => slope l X P (z (r.φ (ψ i))).G
  have first : 0 < l (K.curve (u 1)-P) := station.symm ▸ mul_pos (sub_pos.mpr r.order.2.1) hl
  have second : l (K.curve (u 1)-P) < T := by
    rw [station]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right r.order.2.2 _) hl
  have ct : Tendsto t atTop (𝓝 T) := by
    simpa only [Function.comp_def,c.fixed,t,T,U] using (r.tracks.long_last l).comp c.mono.tendsto_atTop
  have cx : Tendsto (fun i => X ((z (r.φ (ψ i))).G-P)) atTop (𝓝 0) := by
    rw [← axis r.g]
    exact (X.continuous_of_finiteDimensional.tendsto _).comp
      ((r.tracks.last_hit.comp c.mono.tendsto_atTop).sub_const P)
  have cb : Tendsto b atTop (𝓝 0) := by
    have hh := cx.div ct (first.trans second).ne'
    change Tendsto b atTop (𝓝 (0/T)) at hh
    simpa only [zero_div] using hh
  obtain ⟨D,lower,neg⟩ := exists_between (neg_lt_zero.mpr (mul_pos (zero_lt_one.trans r.order.1) hl))
  refine ⟨D,T,t,b,neg,ct,cb,first,second,by rw [e₁]; exact axis r.v,?_⟩
  have same := r.tracks.same_side l X hl r.order.1.le r.order.2.1 r.order.2.2 hd
  have left := (r.tracks.anchor_long l).eventually_lt_const lower
  filter_upwards [c.mono.tendsto_atTop.eventually same,c.mono.tendsto_atTop.eventually left,
    c.flat_subsequence mix no off] with i hs ha line
  have zero : X ((z (r.φ (ψ i))).A - P) = 0 := by
    have sub : Submodule.span ℝ {U} ≤ LinearMap.ker X :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ax)
    have eq : X (P-(z (r.φ (ψ i))).A) = 0 := sub line
    rw [← neg_sub,map_neg,eq,neg_zero]
  rw [c.fixed] at hs ha
  rw [c.a,c.q,c.g]
  refine ⟨pos_of_mul_neg_left ((sub_pos.mp hs.2.2.2.1).trans_eq zero) hs.1.le,
    (lt_div_iff₀ hs.2.1).mp hs.2.2.2.2,ha.le,zero,rfl,?_⟩
  exact (div_mul_cancel₀ _ (hs.2.1.trans hs.2.2.1).ne').symm

end
end Tame.Ray.Box.Mixed.Sweep
