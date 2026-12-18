module

public import IntervalReduction

@[expose] public section

/-!
# Signed displacement columns of a moving frame

The height vector is read in model order V,U,Z,W,A,D. The observations
themselves are recorded in traversal order A,U,V,W,Z,D.
-/
namespace Tame.Ray.Box
open Filter Topology Lift
noncomputable section

def modelToCyclic : Fin 6 → Fin 6 := ![2,1,4,3,0,5]

@[simp] theorem cyclicIndex_modelToCyclic (i : Fin 6) :
    cyclicIndex (modelToCyclic i) = i := by fin_cases i <;> rfl

@[simp] theorem modelToCyclic_cyclicIndex (i : Fin 6) :
    modelToCyclic (cyclicIndex i) = i := by fin_cases i <;> rfl

theorem modelToCyclic_injective : Function.Injective modelToCyclic :=
  (show Function.LeftInverse cyclicIndex modelToCyclic from cyclicIndex_modelToCyclic).injective

/-- Restore the signs of the two equations before mixing the heights. -/
def signedCols (p B D : ℝ) (v y : Model.Point) : Displacement.Columns :=
  fun i => Model.orient i • Model.changed p B D v y i

theorem signedCols_independent {p B D : ℝ} {v y : Model.Point}
    (sec : Model.Sectors (Model.changed p B D v y)) :
    Displacement.Independent (signedCols p B D v y) := by
  intro i j ne
  change area (Model.orient i • Model.changed p B D v y i)
    (Model.orient j • Model.changed p B D v y j) ≠ 0
  rw [area_scaled]
  exact mul_ne_zero (mul_ne_zero (Model.orient_ne _) (Model.orient_ne _)) (area_ne sec ne)

theorem signedCols_tendsto (p : ℝ) {α : Type*} {l : Filter α}
    {B D : α → ℝ} {v y : α → Model.Point} {B₀ D₀ : ℝ} {v₀ y₀ : Model.Point}
    (hb : Tendsto B l (𝓝 B₀)) (hd : Tendsto D l (𝓝 D₀))
    (hv : Tendsto v l (𝓝 v₀)) (hy : Tendsto y l (𝓝 y₀))
    (b0 : B₀ ≠ 0) (d0 : D₀ ≠ 0) (i : Fin 6) :
    Tendsto (fun a => signedCols p (B a) (D a) (v a) (y a) i) l
      (𝓝 (signedCols p B₀ D₀ v₀ y₀ i)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ × Model.Point × Model.Point =>
      Model.changed p z.1 z.2.1 z.2.2.1 z.2.2.2 i) (B₀,D₀,v₀,y₀) := by
    fin_cases i <;> simp [Model.changed] <;> fun_prop (disch := simp [b0, d0])
  exact tendsto_const_nhds.smul
    (hc.tendsto.comp (hb.prodMk_nhds (hd.prodMk_nhds (hv.prodMk_nhds hy))))

/-- Both coordinates of the mixture are the actual signed defects of the
observed points relative to the frame, in units of the displacement scale. -/
theorem signedCols_mix (P : Fin 6 → Space) (H : Space →ₗ[ℝ] ℝ) (d p : ℝ)
    {B D δ : ℝ} (v y : Model.Point) (hb : B ≠ 0) (hd : D ≠ 0) (hδ : δ ≠ 0) :
    Displacement.mix (signedCols p B D v y)
      (fun i => (H (P (modelToCyclic i)) - d) / δ) =
    ((H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace v)) - H (P 2)) / (B * δ),
     (H (frameMap (P 0) (P 1) (P 3) (P 4) p (toSpace y)) - H (P 5)) / (D * δ)) := by
  let h : Fin 6 → ℝ := fun i => (H (P (modelToCyclic i)) - d) / δ
  obtain ⟨r,s⟩ := Model.row_equations p B D hb hd v y h
  rw [Model.row_sum] at r s
  change (∑ i, h i * (Model.orient i * (Model.changed p B D v y i).1),
          ∑ i, h i * (Model.orient i * (Model.changed p B D v y i).2)) = _
  rw [r,s]
  apply Prod.ext <;>
    simp [Model.frame, h, modelToCyclic, frameMap_apply, map_smul, smul_eq_mul] <;>
    field_simp <;> ring

end
end Tame.Ray.Box
