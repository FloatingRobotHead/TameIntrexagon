module

public import ReflectFrame

@[expose] public section

/-!
# Uniform control over both station intervals

Compactness gives a single height tolerance for every frame and station
of the test. The bound is independent of the size of the neighborhoods
used to change the four heights.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem shiftFrame_joint (n : Space) (i : Bool) :
    Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ =>
      D.shiftFrame n (fun j _ => t.1 j) i t.2.1 t.2.2) := by
  have cv : Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ => vertices K D.w t.2.1) :=
    (vertices_continuous K D.w).comp continuous_snd.fst
  have cq := ((continuous_nominal D.hc D.μ D.κ i).comp
    (cv.prodMk continuous_snd.snd)).add ((D.ce i).comp continuous_snd)
  have cw : Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ =>
      correctedFrame n (fun j _ => t.1 j) (vertices K D.w t.2.1)) :=
    continuous_pi fun j => ((continuous_apply j).comp cv).add
      (((continuous_apply j).comp continuous_fst).smul continuous_const)
  have result := ((continuous_evalFrame D.p).comp (cw.prodMk cq)).sub
    ((continuous_evalFrame D.p).comp (cv.prodMk cq))
  convert result using 1
  funext t
  rfl

set_option maxHeartbeats 600000 in
theorem shiftFrame_small (n : Space) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Corrections, (∀ j y, |r j y| < δ) →
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ < ε := by
  let L := (univ : Set (FrameBase D.τ)) ×ˢ Icc 0 (lastStation K)
  have compact : IsCompact L := isCompact_univ.prod isCompact_Icc
  have both (i : Bool) : ∀ᶠ a : Fin 4 → ℝ in 𝓝 0, ∀ x, ∀ s ∈ Icc 0 (lastStation K),
      ‖D.shiftFrame n (fun j _ => a j) i x s‖ < ε := by
    let S := {t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ |
      ‖D.shiftFrame n (fun j _ => t.1 j) i t.2.1 t.2.2‖ < ε}
    have op : IsOpen S := isOpen_lt (D.shiftFrame_joint n i).norm continuous_const
    have center : {(0 : Fin 4 → ℝ)} ×ˢ L ⊆ S := by
      rintro ⟨a,x,s⟩ ⟨ha,_⟩
      obtain rfl : a = 0 := ha
      have eq : correctedFrame n (fun _ _ => 0) (vertices K D.w x) = vertices K D.w x := by
        funext j
        simp only [correctedFrame,zero_smul,add_zero]
      change ‖D.shiftFrame n (fun _ _ => 0) i x s‖ < ε
      simpa only [shiftFrame,eq,sub_self,norm_zero] using pos
    obtain ⟨U,V,ou,_,mu,mv,inside⟩ :=
      generalized_tube_lemma isCompact_singleton compact op center
    filter_upwards [ou.mem_nhds (mu rfl)] with a ha x s hs
    change (a,x,s) ∈ S
    exact inside ⟨ha,mv ⟨mem_univ _,hs⟩⟩
  have all := eventually_all.mpr both
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨δ,pδ,?_⟩
  intro r small i x s hs
  let a := fun j => r j (vertices K D.w x j)
  have mem : a ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff pδ]
    intro j
    rw [Real.norm_eq_abs]
    exact small _ _
  exact sub mem i x s hs

end
end Tame.Ray.Box.ConeTest
