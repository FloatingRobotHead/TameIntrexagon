module

public import FaryMilnor

@[expose] public section

namespace Tame.Curvature
open Direct InnerProductGeometry Filter Topology
noncomputable section

/-- Fáry's planar-projection bound on the six-point certificate. The linear
projection may be oblique. Each of the six polygon edges must survive it. -/
theorem fary_projected_hexagon {v : V6} (tr : TrefoilHexagon v)
    (P : Space →ₗ[ℝ] Space) (idem : ∀ x, P (P x) = P x)
    (edges : ∀ i, P (v (i+1)) ≠ P (v i)) :
    4 * Real.pi ≤ turn6 (P ∘ v) := by
  let L (t : ℝ) : Space →ₗ[ℝ] Space := P + t • (LinearMap.id - P)
  have f (t : ℝ) (x : Space) : L t x = P x + t • (x - P x) := rfl
  have atZero (x : Space) : L 0 x = P x := by simp [f]
  have inv {t : ℝ} (ht : 0 < t) : Function.Injective (L t) := by
    intro a b e
    rw [f,f] at e
    have w := congrArg P e
    simp only [map_add,map_smul,map_sub,idem,sub_self,smul_zero,add_zero] at w
    rw [w] at e
    have h := add_left_cancel e
    have eq := (smul_right_injective Space ht.ne') h
    exact (sub_left_inj).mp eq
  have bound {t : ℝ} (ht : 0<t) : 4*Real.pi ≤ turn6 (L t ∘ v) :=
    (hexagon_total_curvature (tr.affine (LinearEquiv.ofInjectiveEndo (L t) (inv ht)).toAffineEquiv)).le
  let d (i : Fin 6) (t : ℝ) := L t (v (i+1)) - L t (v i)
  have dc (i : Fin 6) : Continuous (d i) := by unfold d; simp only [f]; fun_prop
  have dn (i : Fin 6) : d i 0 ≠ 0 := by simpa only [d,atZero,sub_ne_zero] using edges i
  have ac (i : Fin 6) : ContinuousAt (fun t => angle (d i t) (d (i+1) t)) 0 :=
    (continuousAt_angle (x := (d i 0,d (i+1) 0)) (dn i) (dn (i+1))).comp (f := fun t => (d i t,d (i+1) t))
      ((dc i).continuousAt.prodMk (dc (i+1)).continuousAt)
  have cont : ContinuousAt (fun t => ∑ i : Fin 6, angle (d i t) (d (i+1) t)) 0 :=
    by fun_prop (disch := first | apply ac | assumption)
  have formula (t : ℝ) : turn6 (L t ∘ v) = ∑ i : Fin 6, angle (d i t) (d (i+1) t) := by
    unfold turn6 d
    simp only [Function.comp_apply,add_assoc,show (1 : Fin 6)+1=2 by decide]
  have lower : 4*Real.pi ≤ ∑ i : Fin 6, angle (d i 0) (d (i+1) 0) := by
    apply ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (formula t) ▸ bound ht
  rw [←formula] at lower
  exact lower.trans_eq (by
    have eq : L 0 ∘ v = P ∘ v := funext fun i => atZero (v i)
    rw [eq])
/-- The same six samples give the projection bound in every direction in
which consecutive samples have distinct images. -/
theorem fary_projections_of_knot (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (Set.range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Set.Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ (P : Space →ₗ[ℝ] Space),
      (∀ x, P (P x) = P x) → (∀ i, P (K.curve (t (i+1))) ≠ P (K.curve (t i))) →
      4 * Real.pi ≤ turn6 (P ∘ K.curve ∘ t) := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K ta kn
  exact ⟨t,ord,mem,tr,fun P idem edges => fary_projected_hexagon tr P idem edges⟩
end
end Tame.Curvature
