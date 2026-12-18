module

public import Lateral

@[expose] public section

/-! Synchronize three exact lateral coordinates even when one contact
does not straddle the line. The common scale may have either sign. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other}

namespace Lateral
variable (B : c.Lateral)

def height (t : ℝ) : ℝ := B.F (K.curve t) - B.d

theorem continuous : Continuous B.height :=
  (B.F.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const

theorem small_values {t : ℝ} (ac : c.across (K.curve t))
    (U : Set ℝ) (hu : U ∈ 𝓝 t) (v : ℝ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ s ∈ U, K.curve s ∈ A.P ∧ B.height s = r*v := by
  obtain ⟨line,_,t',X,eq,x,_,cross⟩ := ac
  have fr : Int.fract t' = Int.fract t :=
    K.embedded ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      ((knot_fract K t').trans (eq.trans (knot_fract K t).symm))
  let shift := fun y : ℝ => y - (⌊t'⌋ : ℝ) + (⌊t⌋ : ℝ)
  have hshift : shift t' = t := by
    change Int.fract t' + _ = _
    rw [fr,Int.fract,sub_add_cancel]
  have same (y : ℝ) : K.curve (shift y) = K.curve y := by
    unfold shift
    have e : K.curve (y - (⌊t'⌋ : ℝ)) = K.curve y := by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := y) ⌊t'⌋
    simpa only [mul_one] using (K.periodic.int_mul ⌊t⌋ (y - (⌊t'⌋ : ℝ))).trans e
  have near : shift ⁻¹' U ∈ 𝓝 t' :=
    (show Continuous shift by unfold shift; fun_prop).continuousAt.preimage_mem_nhds
      (by rwa [hshift])
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem near (mem_interior_iff_mem_nhds.mp cross.1))
  have zero : B.F (K.curve t' - X) = 0 := by
    rw [map_sub,eq,B.zero _ line,B.zero _ x,sub_self]
  obtain ⟨Y,hY,non⟩ := B.nontrivial
  have notzero : B.F (Y-X) ≠ 0 := by rw [map_sub,B.zero _ x]; exact sub_ne_zero.mpr non
  obtain ⟨⟨p,hp,_,neg⟩,⟨q,hq,_,pos⟩⟩ :=
    cross.2 B.F zero ⟨Y,hY,notzero⟩ _ (Ioo_mem_nhds ha hb)
  rw [map_sub,B.zero _ x] at neg pos
  have cv : Tendsto (fun r : ℝ => r*v) (𝓝 0) (𝓝 0) := by
    have cv : Continuous (fun r : ℝ => r*v) := continuous_id.mul continuous_const
    simpa only [zero_mul] using cv.tendsto 0
  filter_upwards [cv.eventually (Ioo_mem_nhds neg pos)] with r hr
  have mem : r*v ∈ B.height '' Ioo a b :=
    isPreconnected_Ioo.intermediate_value hp hq B.continuous.continuousOn ⟨hr.1.le,hr.2.le⟩
  obtain ⟨s,hs,hit⟩ := mem
  refine ⟨shift s,(sub hs).1,?_,?_⟩
  · rw [same]; exact (sub hs).2
  · unfold height at *
    rw [same]; exact hit

def Synchronized : Prop :=
  ∀ (x y : ℝ), c.across (K.curve x) → c.across (K.curve y) →
  ∀ u : Fin 6, u ≠ modelToCyclic c.i → u ≠ modelToCyclic c.j →
  ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, ∀ W ∈ 𝓝 (c.t u), ∀ R ∈ 𝓝 (0 : ℝ),
  ∀ α β γ : ℝ, γ ≠ 0 →
    ∃ r ∈ R, r ≠ 0 ∧
      (∃ s ∈ U, K.curve s ∈ A.P ∧ B.height s = r*α) ∧
      (∃ s ∈ V, K.curve s ∈ A.P ∧ B.height s = r*β) ∧
      (∃ s ∈ W, s ∈ interior (K.curve ⁻¹' A.P) ∧ B.height s = r*γ)

theorem synchronized (free : c.freeLine) : B.Synchronized := by
  intro x y ax ay u hi hj U hu V hv W hw R hr α β γ ng
  let f := fun s => B.height s / γ
  have hf : Tendsto f (𝓝 (c.t u)) (𝓝 0) := by
    have eq : B.height (c.t u) = 0 := sub_eq_zero.mpr (B.vanishes u)
    simpa only [eq,zero_div] using (B.continuous.tendsto (c.t u)).div_const γ
  have region := inter_mem hw (hf.eventually
    ((eventually_mem_set.mpr hr).and ((B.small_values ax U hu α).and (B.small_values ay V hv β))))
  obtain ⟨s,⟨hs,hr',h₁,h₂⟩,inside,off⟩ :=
    mem_closure_iff_nhds.mp (free.2.2 u hi hj) _ region
  have non : B.height s ≠ 0 := sub_ne_zero.mpr fun e =>
    off (B.exact_on _ (interior_subset (s := K.curve ⁻¹' A.P) inside) e)
  exact ⟨f s,hr',div_ne_zero non ng,h₁,h₂,s,hs,inside,(div_mul_cancel₀ _ ng).symm⟩

end Lateral
end
end Tame.Ray.Box.ScaleArray.Cluster
