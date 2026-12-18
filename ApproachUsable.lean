module

public import ApproachPairOrder

@[expose] public section

/-!
# Combining two records at a transverse limit

Let the middle contact shrink towards its limiting position. Use that
position as the first vertex. The transverse rear endpoints give a
subinterval crossing the axis, retained in every mixed pentagon.
The final moving contact may come from a different record.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {l X : Space →ₗ[ℝ] ℝ} {b : ℕ → ℝ}

theorem Coherent.usable (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < area l X (longitudinal r.A r.W r.Z p) (transverse r.W r.Z rev))
    (avoids : ∀ᶠ i in atTop, (z (r.φ (ψ i))).V ∉ A.J)
    (cross : ∀ᶠ i in atTop, E.H (K.curve (b i)) = E.d ∧
      (Access K E (-1) (z (r.φ (ψ i))).V ∨ Access K E 1 (K.curve (b i))) ∧
      (if rev then u 3 < b i ∧ b i < u 5 else u 5 < b i ∧ b i < u 3)) :
    Usable A E P l X (l (K.curve (u 1)-P)) (fun i => (z (r.φ (ψ i))).V)
      (fun i => K.curve (b i)) := by
  let U := longitudinal r.A r.W r.Z p
  let T := transverse r.W r.Z rev
  let R := (1-p) • r.W + p • r.Z
  have behind := c.behind hl ax hd
  have off : T ∉ Submodule.span ℝ {U} := by
    intro mem
    have sub : Submodule.span ℝ {U} ≤ LinearMap.ker X :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ax)
    have e : X (transverse r.W r.Z rev) = 0 := sub mem
    rw [area,ax,e,zero_mul,mul_zero,sub_zero] at hd
    exact lt_irrefl _ hd
  have apart : X (r.Z-r.W) ≠ 0 := by
    intro e
    rw [area,ax,zero_mul,sub_zero] at hd
    cases rev <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,map_neg,e,neg_zero,
      mul_zero,lt_self_iff_false] at hd
  have blend : X (R-P) = 0 := by
    have rel : R-P = (1-r.a) • U := by
      rw [r.fixed_position c.fixed]
      unfold U R longitudinal
      module
    rw [rel,map_smul,show X U = 0 from ax,smul_zero]
  obtain ⟨⟨_,⟨w,hw,rfl⟩,neg⟩,⟨_,⟨g,hg,rfl⟩,pos⟩⟩ :=
    straddle_of_blend c.rear.rear c.rear.tip c.hp c.hs blend apart
  have interval : uIcc w g ⊆ uIcc (u 2) (u 3) := fun _ hf =>
    ⟨(le_min hw.1 hg.1).trans hf.1,hf.2.trans (max_le hw.2 hg.2)⟩
  have inside (f) (hf : f ∈ uIcc w g) : K.curve f ∈ A.J :=
    c.rear.band.inside ⟨f,interval hf,rfl⟩
  have ct (j : Fin 6) : Tendsto (fun i => K.curve (v i j)) atTop (𝓝 (K.curve (u j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv j)
  have e₁ : K.curve (u 1) = r.A + r.v • U := tendsto_nhds_unique (ct 1)
    ((r.tracks.middle_hit.comp c.mono.tendsto_atTop).congr (fun i => (c.q i).symm))
  have e₅ : K.curve (u 5) = P :=
    tendsto_nhds_unique (ct 5) (tendsto_const_nhds.congr (fun i => (c.t i).symm))
  have rel : K.curve (u 1)-P = (r.v-r.a) • U := by
    rw [e₁,r.fixed_position c.fixed]
    unfold U
    module
  have high : 0 < l (K.curve (u 1)-P) := by
    rw [rel,map_smul,smul_eq_mul]
    exact mul_pos (sub_pos.mpr r.order.2.1) hl
  have zero : X (K.curve (u 1)-P) = 0 := by
    rw [rel,map_smul,show X U = 0 from ax,smul_zero]
  have left : K.curve (u 1) ≠ K.curve (u 2) := by
    intro e
    have h := behind _ ⟨u 2,left_mem_uIcc,e.symm⟩ zero
    exact high.not_ge h.le
  have right : K.curve (u 1) ≠ K.curve (u 5) := by
    intro e
    rw [e,e₅,sub_self,map_zero] at high
    exact lt_irrefl _ high
  have inP {B : Space} (mem : B ∈ A.P) : E.H B = E.d := by rw [E.plane] at mem; exact mem
  have first : E.H (K.curve (u 1)) = E.d := by
    apply tendsto_nhds_unique ((E.H.continuous_of_finiteDimensional.tendsto _).comp (ct 1))
    apply tendsto_const_nhds.congr
    intro i
    change E.d = E.H (K.curve (v i 1))
    rw [c.q]
    exact (inP (c.on _).1).symm
  refine ⟨w,g,u 1,u 5,e₅,rfl,zero,⟨mem_uIoo_of_lt neg pos,?_⟩,c.pos,inside,?_⟩
  · intro f hf e
    exact (behind _ ⟨f,interval hf,rfl⟩ e).trans high
  apply Eventually.frequently
  filter_upwards [c.eventually_after mix no off avoids.frequently,avoids,cross,
    approach_pair_order c.cv c.ord left right] with i past out hit ord
  refine ⟨v i 1,b i,c.q i,rfl,hit.2.1.imp_right (fun h => ⟨h,Or.inr out⟩),?_⟩
  intro f hf
  refine ⟨ord past _ hit.2.2 _ (interval hf),?_⟩
  intro j
  fin_cases j
  · exact first
  · exact inP ((c.q i).symm ▸ (c.on (r.φ (ψ i))).1)
  · exact inP (A.pin.right.on_plane (inside f hf))
  · exact hit.1
  · exact inP (e₅.symm ▸ c.planeP)

end
end Tame.Ray.Box.Mixed.Sweep
