module

public import SweepThresholdLift
public import SweepTripleExtract

@[expose] public section

/-! The limiting V and G are both farther along the limiting line
than P. If either one belonged to the limiting rear arc, the segment
from the rear blend to it would contain P. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {rev : Bool} {m : ℕ} {P : Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {μ : ℕ → ℝ} {z : ℕ → Triple} {p : ℝ}

private theorem axis_inside {B U : Space} {a b : ℝ}
    (ha : 1 < a) (hb : a < b) :
    B + a • U ∈ segment ℝ (B + U) (B + b • U) := by
  have pos := sub_pos.mpr (ha.trans hb)
  rw [segment_eq_image']
  refine ⟨(a-1)/(b-1),⟨(div_pos (sub_pos.mpr ha) pos).le,
    (div_le_one pos).mpr (sub_le_sub hb.le le_rfl)⟩,?_⟩
  simp only [show B + b • U - (B + U) = (b-1) • U by module,
    smul_smul,div_mul_cancel₀ _ pos.ne']
  module

structure RearLimit (K : Knot) (J : Set Space) (u : Fin 6 → ℝ) (W Z P : Space) : Prop where
  band : RearBand K J u (K.curve '' uIcc (u 2) (u 3))
  rear : W ∈ K.curve '' uIcc (u 2) (u 3)
  tip : Z ∈ K.curve '' uIcc (u 2) (u 3)
  different : u 2 ≠ u 3
  clear : ∀ Y ∈ segment ℝ W Z, ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rear_of_lifts (s : Limit p rev μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) {ψ : ℕ → ℕ} (mono : StrictMono ψ)
    (cv : Tendsto v atTop (𝓝 u)) (lifts : ∀ i, Lifted A m rev P (v i))
    (q : ∀ i, K.curve (v i 1) = (z (s.φ (ψ i))).V)
    (w : ∀ i, K.curve (v i 2) = if rev then (z (s.φ (ψ i))).W else (z (s.φ (ψ i))).Z)
    (z' : ∀ i, K.curve (v i 3) = if rev then (z (s.φ (ψ i))).Z else (z (s.φ (ψ i))).W)
    (g : ∀ i, K.curve (v i 4) = (z (s.φ (ψ i))).G)
    (diff : u 2 ≠ u 3)
    (clear : ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F) :
    RearLimit K A.J u s.W s.Z P := by
  let U := longitudinal s.A s.W s.Z p
  let C := K.curve '' uIcc (u 2) (u 3)
  have ct (j : Fin 6) :
      Tendsto (fun i => K.curve (v i j)) atTop (𝓝 (K.curve (u j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv j)
  have rear : (K.curve (u 2) = s.W ∧ K.curve (u 3) = s.Z) ∨
      (K.curve (u 2) = s.Z ∧ K.curve (u 3) = s.W) := by
    cases rev
    · exact Or.inr ⟨tendsto_nhds_unique (ct 2)
        ((s.cz.comp mono.tendsto_atTop).congr fun i => (w i).symm),
        tendsto_nhds_unique (ct 3) ((s.cw.comp mono.tendsto_atTop).congr fun i => (z' i).symm)⟩
    exact Or.inl ⟨tendsto_nhds_unique (ct 2)
      ((s.cw.comp mono.tendsto_atTop).congr fun i => (w i).symm),
      tendsto_nhds_unique (ct 3) ((s.cz.comp mono.tendsto_atTop).congr fun i => (z' i).symm)⟩
  have fst : K.curve (u 2) ∈ C := mem_image_of_mem _ left_mem_uIcc
  have snd : K.curve (u 3) ∈ C := mem_image_of_mem _ right_mem_uIcc
  have hy : s.W ∈ C ∧ s.Z ∈ C ∧ segment ℝ s.W s.Z = segment ℝ (K.curve (u 2)) (K.curve (u 3)) := by
    rcases rear with ⟨hw,hz⟩|⟨hz,hw⟩
    · exact ⟨hw ▸ fst,hz ▸ snd,by rw [hw,hz]⟩
    exact ⟨hw ▸ snd,hz ▸ fst,by rw [hw,hz,segment_symm]⟩
  have out : ∀ Y ∈ segment ℝ s.W s.Z, ∀ F ∈ C, P ∉ segment ℝ Y F := by
    rw [hy.2.2]
    exact clear
  have blend : s.A + U ∈ segment ℝ s.W s.Z := by
    unfold U longitudinal
    rw [add_sub_cancel]
    exact ⟨1-p,p,(sub_pos.mpr hs).le,hp.le,by ring,rfl⟩
  have pre : P = s.A + s.a • U := tendsto_nhds_unique tendsto_const_nhds
    (s.tracks.first_hit.congr fun i => fixed _)
  have eq₁ : K.curve (u 1) = s.A + s.v • U := tendsto_nhds_unique (ct 1)
    ((s.tracks.middle_hit.comp mono.tendsto_atTop).congr fun i => (q i).symm)
  have eq₄ : K.curve (u 4) = s.A + s.g • U := tendsto_nhds_unique (ct 4)
    ((s.tracks.last_hit.comp mono.tendsto_atTop).congr fun i => (g i).symm)
  refine ⟨band_of_limit (rev := rev) cv (fun i => (lifts i).ord) A.right_closed
    (fun i => (lifts i).arc) ?_,hy.1,hy.2.1,diff,out⟩
  intro F hF
  have no := out _ blend F hF
  rw [pre] at no
  constructor
  · intro e
    rw [e,eq₁] at no
    exact no (axis_inside s.order.1 s.order.2.1)
  intro e
  rw [e,eq₄] at no
  exact no (axis_inside s.order.1 (s.order.2.1.trans s.order.2.2))

end
end Tame.Ray.Box.Mixed.Sweep
