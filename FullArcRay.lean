module

public import FullArcMarked
public import SweepTripleRaw

@[expose] public section

/-!
# Actual limiting hits of a single far record

The station factors have a common positive margin above one and from
each other. Extract just these two scalars. The longitudinal direction
converges to the unperturbed secant, and the transverse term and the
recording error both tend to zero.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

private theorem ray_agreement {t : ℕ → Fin 6 → ℝ} {q : Fin 6 → ℝ}
    {p μ s : ℕ → ℝ} {d : ℝ} {j : Bool}
    (ct : Tendsto t atTop (𝓝 q)) (cp : Tendsto p atTop (𝓝 0))
    (cm : Tendsto μ atTop (𝓝 0)) (cs : Tendsto s atTop (𝓝 d))
    (approx : ∀ i, ‖hit K (t i) j - ideal (K.curve (t i 0)) (K.curve (t i 3))
        (K.curve (t i 4)) j (p i) (μ i) (s i)‖ ≤ μ i ^ 2) :
    hit K q j = K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)) := by
  let X (i) := hit K (t i) j
  let Y (i) := ideal (K.curve (t i 0)) (K.curve (t i 3)) (K.curve (t i 4)) j (p i) (μ i) (s i)
  have c (l) : Tendsto (fun i => K.curve (t i l)) atTop (𝓝 (K.curve (q l))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp ct l)
  have cx : Tendsto X atTop (𝓝 (hit K q j)) := c (if j then 5 else 2)
  have cu : Tendsto (fun i => longitudinal (K.curve (t i 0)) (K.curve (t i 3))
      (K.curve (t i 4)) (p i)) atTop (𝓝 (K.curve (q 3)-K.curve (q 0))) := by
    simpa only [longitudinal,sub_zero,one_smul,zero_smul,add_zero] using
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul (c 3)).add (cp.smul (c 4))).sub (c 0)
  have cv : Tendsto (fun i => transverse (K.curve (t i 3)) (K.curve (t i 4)) j) atTop
      (𝓝 (transverse (K.curve (q 3)) (K.curve (q 4)) j)) := by
    cases j
    · exact ((c 4).sub (c 3)).neg
    exact (c 4).sub (c 3)
  have lat : Tendsto (fun i => Model.ξ (μ i) (s i)) atTop (𝓝 0) := by
    simpa [Model.ξ] using (cm.mul cs).sub ((cm.mul (cs.sub_const 1)).div_const 4)
  have cy : Tendsto Y atTop (𝓝 (K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)))) := by
    simpa only [Y,ideal,outer,zero_smul,sub_zero] using ((c 0).add (cs.smul cu)).sub (lat.smul cv)
  have err : Tendsto (fun i => X i - Y i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) approx (by simpa using cm.pow 2)
  exact sub_eq_zero.mp (tendsto_nhds_unique (cx.sub cy) err)

theorem ray_limits {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop) {rev : Bool}
    {z : ∀ i, (A.test (m i) 0 (k i)).S}
    (acc : ∀ i, accurate A (m i) 0 (k i))
    (far : ∀ i, A.mark (z i) (!rev) < A.mark (z i) rev)
    {q : Fin 6 → ℝ} (cv : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)) :
    ∃ d b : ℝ, 1 < d ∧ d < b ∧ K.curve (q 3) ≠ K.curve (q 0) ∧
      hit K q (!rev) = K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)) ∧
      hit K q rev = K.curve (q 0) + b • (K.curve (q 3)-K.curve (q 0)) := by
  let t (i) := A.clock6 (z i)
  let s (i) (j : Bool) := stationFactor (A.R 0).c (K.curve (t i 0)) (K.curve (t i 3))
    (A.mark (z i) j)
  have cp : Tendsto (fun i => A.p (m i)) atTop (𝓝 0) := A.p_zero.comp hm
  have cm : Tendsto (fun i => A.μ (m i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze cp (fun i => (A.sizes (m i) 0).2.2.1.le) ?_
    intro i
    obtain ⟨_,_,pos,lt,_⟩ := A.sizes (m i) 0
    linarith only [pos,lt]
  have c (j) : Tendsto (fun i => K.curve (t i j)) atTop (𝓝 (K.curve (q j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv j)
  have cu : Tendsto (fun i => longitudinal (K.curve (t i 0)) (K.curve (t i 3))
      (K.curve (t i 4)) (A.p (m i))) atTop (𝓝 (K.curve (q 3)-K.curve (q 0))) := by
    simpa only [longitudinal,sub_zero,one_smul,zero_smul,add_zero] using
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul (c 3)).add (cp.smul (c 4))).sub (c 0)
  obtain ⟨δ,positive,long⟩ := longitudinal_bound A
  have lower : δ ≤ ‖K.curve (q 3)-K.curve (q 0)‖ := by
    apply ge_of_tendsto cu.norm
    filter_upwards [hm.eventually long] with i hi
    exact hi 0 (k i) (z i)
  have ne := sub_ne_zero.mp (norm_pos_iff.mp (positive.trans_le lower))
  let B := Icc (1+A.margin) A.upper
  have mem (i) : (s i (!rev),s i rev) ∈ B ×ˢ B :=
    ⟨factor_bound A (z i) (!rev),factor_bound A (z i) rev⟩
  obtain ⟨⟨d,b⟩,hd,φ,mono,lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (s i (!rev),s i rev)) mem
  have cd : Tendsto (fun i => s (φ i) (!rev)) atTop (𝓝 d) := lim.fst_nhds
  have cb : Tendsto (fun i => s (φ i) rev) atTop (𝓝 b) := lim.snd_nhds
  have gap (i) : s i (!rev) + A.margin ≤ s i rev := by
    have g := factor_gap A (z i) (!rev) (by simpa using far i)
    simp only [Bool.not_not] at g
    exact g
  have db := le_of_tendsto_of_tendsto' (cd.add_const A.margin) cb (fun i => gap (φ i))
  have eq (j : Bool) (r : ℝ) (cs : Tendsto (fun i => s (φ i) j) atTop (𝓝 r)) :
      hit K q j = K.curve (q 0) + r • (K.curve (q 3)-K.curve (q 0)) :=
    ray_agreement (cv.comp mono.tendsto_atTop) (cp.comp mono.tendsto_atTop)
      (cm.comp mono.tendsto_atTop) cs (fun i => acc (φ i) (z (φ i)) j)
  exact ⟨d,b,(lt_add_of_pos_right _ A.margin_pos).trans_le hd.1.1,
    (lt_add_of_pos_right _ A.margin_pos).trans_le db,ne,eq _ _ cd,eq _ _ cb⟩

end
end Tame.Ray.Box.Common
