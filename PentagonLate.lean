module

public import PlanarPentagon

@[expose] public section

/-!
# Keeping two moving vertices of a strict pentagon

First choose a strict pentagon in the interior of the prescribed
neighborhood. Replacing its two fixed entries by nearby planar entries
then preserves both the neighborhood and strictness. The other three
entries can remain unchanged for the entire tail.
-/
namespace Tame.Triangle
open Set Filter Topology

def Approximable (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (t : Fin 5 → ℝ) (i j : Fin 5) : Prop :=
  ∀ U ∈ 𝓝 t, ∃ v ∈ U, v i = t i ∧ v j = t j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M

theorem Approximable.late {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    {t : Fin 5 → ℝ} {i j : Fin 5} {s : ℕ → Fin 5 → ℝ}
    (ap : Approximable K H d M t i j) (conv : Tendsto s atTop (𝓝 t))
    (off : H M ≠ d) (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d) :
    ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, ∃ v ∈ U, v i = s n i ∧ v j = s n j ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  intro U hu
  obtain ⟨v,hv,vi,vj,plane,strict⟩ := ap (interior U) (interior_mem_nhds.mpr hu)
  let w := fun n b => if b = i ∨ b = j then s n b else v b
  have lim : Tendsto w atTop (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun b => ?_
    by_cases h : b = i ∨ b = j
    · have eq : v b = t b := by rcases h with rfl | rfl <;> assumption
      simpa only [w, if_pos h, eq] using tendsto_pi_nhds.mp conv b
    · simp only [w, if_neg h]
      exact tendsto_const_nhds
  have clim : Tendsto (fun n => K.curve ∘ w n) atTop (𝓝 (K.curve ∘ v)) :=
    tendsto_pi_nhds.mpr fun b =>
      (K.continuous.tendsto (v b)).comp (tendsto_pi_nhds.mp lim b)
  filter_upwards [pi,pj,lim (mem_interior_iff_mem_nhds.mp hv),
    clim.eventually (strict.open_in_plane off)] with n hi hj hn good
  have on (b : Fin 5) : H (K.curve (w n b)) = d := by
    unfold w
    split
    · next h => rcases h with rfl | rfl <;> assumption
    · exact plane b
  exact ⟨w n,hn,by simp [w],by simp [w],on,good on⟩

end Tame.Triangle
