module

public import StrongFieldBasic
public import EqualSignsNear

@[expose] public section

/-!
# One continuous family combining the two displacements

The frame correction and the opposing ray field are bounded separately
before they are combined. Their dependence on the amplitude is affine,
including at zero. A single cutoff localizes both terms to the chosen
set of frames.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} {P : Set Space}
    {Z : Set FourPoints} {α : FourPoints → ℝ} {ε : ℝ}

private theorem mixField_bound {G H : Field} {M : ℝ} (he : 0 < ε)
    (small : ∀ i z, ‖G i z‖ ≤ ε/2) (hm : 0 < M) (bounded : ∀ i z, ‖H i z‖ ≤ M)
    (unit : ∀ v, α v ∈ Icc 0 1) :
    ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i z, ‖mixField α G H e i z‖ ≤ ε := by
  refine ⟨(ε/2)/M,div_pos (half_pos he) hm,?_⟩
  intro e le i z
  have h : ‖e • H i z‖ ≤ ε/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bounded i z) (abs_nonneg e)).trans
      ((lt_div_iff₀ hm).mp le).le
  have sub : ‖e • H i z - G i z‖ ≤ ε :=
    (norm_sub_le _ _).trans ((add_le_add h (small i z)).trans_eq (add_halves ε))
  rw [mixField,norm_smul_of_nonneg (unit z.1).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unit z.1).2).trans sub

theorem combinedField (D : ConeTest K) (E : PlaneEquation P)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (he : 0 < ε) {r : Space → ℝ} (cr : Continuous r)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame E.n (fun _ => r) i x s‖ ≤ ε/2)
    (ca : Continuous α) (unit : ∀ v, α v ∈ Icc 0 1) (zero : ∀ v, v ∉ Z → α v = 0) :
    ∃ F : ℝ → Field, (∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2)) ∧
      (∀ e i, Continuous (F e i)) ∧
      (∀ e z, z ∈ D.shifted (F e) 1 →
        D.AdjustedHits E.n (fun _ y => α (vertices K D.w z.1) * r y)
          (D.oppField E) (α (vertices K D.w z.1)*e) z) ∧
      (∀ i v, v ∉ Z → ∀ e s, F e i (v,s) = 0) ∧
      ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F e i (v,s)‖ ≤ ε := by
  obtain ⟨G,cg,small,eg⟩ := D.shiftField seam E.n (r := fun _ => r) (fun _ => cr) (half_pos he) bound
  obtain ⟨M,hm,H,ch,bounded,eh⟩ := D.boundField (D.oppField E) (D.oppField_cont E)
  obtain ⟨C,hc,limit⟩ := mixField_bound he small hm bounded unit
  refine ⟨mixField α G H,?_,?_,D.mixField_hits eg eh α,?_,C,hc,
    fun e he i v s _ => limit e he i (v,s)⟩
  · intro i
    exact (ca.comp continuous_snd.fst).smul
      ((continuous_fst.smul ((ch i).comp continuous_snd)).sub ((cg i).comp continuous_snd))
  · intro e i
    have hh := (ca.comp (continuous_fst (X := FourPoints) (Y := ℝ))).smul (((ch i).const_smul e).sub (cg i))
    convert hh using 1
    funext p
    rfl
  intro i v out e s
  simp only [mixField,zero v out,zero_smul]

end
end Tame.Ray.Box.ConeTest
