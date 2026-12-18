module

public import FlatLimitBoundary

@[expose] public section

/-!
# The collinear diagonal inherits the prescribed line exclusions

The two rear vertices remain distinct because the rear level stays
positive. Their chord therefore identifies the limiting model axis
with the line of the boundary key.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem flat_axis {B W Z : Space} {b : Bool} {p : ℝ}
    (h : transverse W Z b ∈ Submodule.span ℝ {longitudinal B W Z p}) :
    W ∈ axisLine B (longitudinal B W Z p) ∧ Z ∈ axisLine B (longitudinal B W Z p) := by
  let U := longitudinal B W Z p
  let S := Submodule.span ℝ {U}
  have d : Z-W ∈ S := by
    cases b
    · exact neg_mem_iff.mp h
    exact h
  have w : W - B ∈ S := by
    rw [show W - B = U - p • (Z-W) by unfold U longitudinal; module]
    exact S.sub_mem (Submodule.subset_span (mem_singleton _)) (S.smul_mem _ d)
  exact ⟨w,by
    change Z-B ∈ S
    rw [show Z-B = (Z-W)+(W-B) by abel]
    exact S.add_mem d w⟩

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {m : ℕ} {k : ℕ → ℕ} {p z : ∀ n, (A.test m n (k n)).S} {rev : Bool}

theorem Limit.flat_line
    (r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)))
    (flat : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}) :
    r.W ≠ r.Z ∧ ∃ l : LineParam,
      through K l = axisLine r.A (longitudinal r.A r.W r.Z (A.p m)) ∧
      through K l ∉ L ∧ through K l ∉ rationalLines K := by
  obtain ⟨φ,x,l,mono,cv,_,zero,rear,w,t,safe⟩ := FlatLimit.diagonal_limit A.control A.pos A.small
    m r.φ (k ∘ r.φ) r.mono.tendsto_atTop (fun j => z (r.φ j))
  have lim (i : Fin 4) : Tendsto
      (fun j => ((A.test m (r.φ (φ j)) (k (r.φ (φ j)))).base (z (r.φ (φ j)))).val i)
      atTop (𝓝 (vertices K 0 x i)) := by
    have c := (((continuous_apply i).comp (vertices_continuous K 0)).tendsto x).comp cv
    simp only [Function.comp_def,FlatLimit.atZero_vertices] at c
    exact c
  have a : vertices K 0 x 0 = r.A := tendsto_nhds_unique (lim 0) (r.ca.comp mono.tendsto_atTop)
  have b : vertices K 0 x 2 = r.W := tendsto_nhds_unique (lim 2) (r.cw.comp mono.tendsto_atTop)
  have c : vertices K 0 x 3 = r.Z := tendsto_nhds_unique (lim 3) (r.cz.comp mono.tendsto_atTop)
  have ne : r.W ≠ r.Z := by
    rw [← b,← c]
    change K.curve (start x true) ≠ K.curve (start x true + gap 0 x true)
    rw [show gap 0 x true = (x.2 true).val by simp [gap]]
    exact knot_distinct K (by linarith [rear.1]) (by linarith [rear.2])
  rw [b] at w
  rw [c] at t
  obtain ⟨wa,za⟩ := flat_axis flat
  have eq : through K l = axisLine r.A (longitudinal r.A r.W r.Z (A.p m)) :=
    (chord_line w t ne).symm.trans (chord_line wa za ne)
  have anchor : vertices K 0 x 0 ∈ through K l := by rw [a,eq]; simp [axisLine]
  have front : vertices K 0 x 1 = vertices K 0 x 0 := by
    change K.curve (start x false + gap 0 x false) = K.curve (start x false)
    simp [gap,zero]
  have ok := safe (by
    intro i
    fin_cases i
    · exact anchor
    · rw [show (⟨1,by decide⟩ : Fin 4) = 1 from rfl,front]
      exact anchor
    · exact b.symm ▸ w
    · exact c.symm ▸ t)
  exact ⟨ne,l,eq,ok.avoids,ok.good⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
