module

public import Tame.SixTimes
public import Tame.ImageSpan

@[expose] public section

/-! If at most two of the fitted curve points can leave a plane, then all
six lie in that plane. The scalar equation is pulled back through the
actual affine frame, including when the frame is singular. -/
namespace Tame.Ray.Split
open Model Lift
noncomputable section

theorem Fit.plane_four {K : Knot} {t : Fin 6 → ℝ} {p u v : ℝ} {X Y : Model.Point}
    (fit : Fit K t p u v X Y) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (few : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → H (K.curve (t i)) ≠ d →
      H (K.curve (t j)) ≠ d → H (K.curve (t k)) = d) :
    ∀ i, H (K.curve (t i)) = d := by
  intro i
  by_contra hi
  obtain ⟨j,ij,rest⟩ : ∃ j, i ≠ j ∧ ∀ k, i ≠ k → j ≠ k → H (K.curve (t k)) = d := by
    by_cases h : ∃ j, i ≠ j ∧ H (K.curve (t j)) ≠ d
    · obtain ⟨j,ij,hj⟩ := h
      exact ⟨j,ij,fun k ik jk => few i j k ij ik jk hi hj⟩
    · obtain ⟨j,ji⟩ := exists_ne i
      exact ⟨j,ji.symm,fun k ik _ => Classical.byContradiction fun hk => h ⟨k,ik,hk⟩⟩
  let g := H.toAffineMap.comp (knotFrame K t p) - AffineMap.const ℝ Space d
  let z (a : Fin 6) := g (modelSpaceVertex p X Y a)
  have at_time (k) : z (cyclicIndex k) = H (K.curve (t k)) - d := by
    change H (frameMap _ _ _ _ p (modelSpaceVertex p X Y (cyclicIndex k))) - d = _
    rw [frameMap_projection, frame_at_time K t fit.red fit.blue]
  have ker : kernel (changed p u v X Y) z :=
    affine_kernel (zero_lt_one.trans fit.beyondRed).ne' (zero_lt_one.trans fit.beyondBlue).ne' g
  have van (a) (ai : a ≠ cyclicIndex i) (aj : a ≠ cyclicIndex j) : z a = 0 := by
    obtain ⟨k,rfl⟩ := cyclicIndex_bijective.surjective a
    rw [at_time]
    exact sub_eq_zero.mpr (rest k (fun e => ai (congrArg _ e.symm)) (fun e => aj (congrArg _ e.symm)))
  apply hi
  apply sub_eq_zero.mp
  rw [← at_time]
  rcases (cyclicIndex_bijective.injective.ne ij).lt_or_gt with lt | gt
  · exact fit.sectors.kernel_pair ker lt van _
  · exact fit.sectors.kernel_pair ker gt (fun k kj ki => van k ki kj) _

end
end Tame.Ray.Split
