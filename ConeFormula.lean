module

public import ConeTest

@[expose] public section

/-!
# The signed displacement identity for nearby shifted hits

Strictness at the limiting record removes both cutoffs in a neighbourhood.
At a shifted hit, the difference between the frame evaluation and the curve
point is exactly the prescribed displacement, with its original sign.
-/
namespace Tame.Ray.Box.ConeTest
open Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem distAt_ne_of_nonneg (i : Bool) {z : TestPoint D.τ}
    (h : 0 ≤ D.value i z) : D.distAt i z ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (div_nonneg h (le_max_of_le_left D.hc.le))).ne'

theorem distAt_ne (i : Bool) {z : TestPoint D.τ} (h : z ∈ D.S) : D.distAt i z ≠ 0 := by
  obtain ⟨_,_,_,hr,hs,_⟩ := h
  apply D.distAt_ne_of_nonneg
  cases i
  · exact hr.1
  · exact hs.1

private theorem shifted_height (H : Space →ₗ[ℝ] ℝ) {x y v : Space} {ε b : ℝ}
    (he : 0 < ε) (hb : b ≠ 0) (hit : x - ε • v = y) :
    (H x - H y) / (b * ε) = H v / b := by
  rw [← hit, map_sub, map_smul, smul_eq_mul, sub_sub_cancel]
  field_simp

theorem shifted_mix (F : Field) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) {z₀ : TestPoint D.τ}
    (r : D.Real z₀) (s : D.strict z₀) :
    ∀ᶠ z in 𝓝 z₀, ∀ ε : ℝ, 0 < ε → z ∈ D.shifted F ε →
      Displacement.mix (D.cols z) (fun k => (H (K.curve (D.time z k)) - d) / ε) =
        D.target H F z := by
  filter_upwards [StrictAt.eventually_pair s D.ht D.hc D.he D.ce r] with z eq
  rintro ε he ⟨_,_,_,hr,hs,red,blue,_⟩
  have hb := D.distAt_ne_of_nonneg false (z := z) hr.1
  have hd := D.distAt_ne_of_nonneg true (z := z) hs.1
  rw [moved, eq.1] at red
  rw [moved, eq.2] at blue
  let P : Fin 6 → Space := fun j => K.curve (timesOf D.hw D.hs z j)
  refine (signedCols_mix P H d D.p (D.sample false z) (D.sample true z) hb hd he.ne').trans ?_
  exact Prod.ext (shifted_height H he hb red) (shifted_height H he hd blue)

end
end Tame.Ray.Box.ConeTest
