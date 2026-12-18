module

public import LineJoin
public import MarkerIntervals

@[expose] public section

/-!
# Pinned lateral recovery

When a marker approaches the exceptional contact, its distance to
the original curve parameter at that contact need have no uniform lower
bound. Realize every sufficiently close planar point off the limiting
line at this position. Two straddling contacts supply the residual
lateral coordinates. Both selected positions stay fixed.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster.Lateral
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5}

theorem pinned_scale (h : Fin 5 → ℝ) (n : Space) (hi : h i = 0) (hj : h j = 0)
    (ki : k ≠ i) (kj : k ≠ j)
    (plane : ∀ b, K.curve (p b) ∈ A.P) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (V : Set (Fin 5 → Space))
    (hu : U ∈ 𝓝 p) (hv : V ∈ 𝓝 (fun b => K.curve (p b) + h b • n)) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ (r : ℝ) (v : Fin 5 → ℝ), r ≠ 0 ∧ v ∈ U ∧ v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, K.curve (v b) ∈ A.P) ∧
      (fun b => scale B.F B.d n r⁻¹ (K.curve (v b))) ∈ V := by
  let Q (b) := K.curve (p b) + h b • n
  obtain ⟨δ,hd,U'⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ε,he,V'⟩ := Metric.mem_nhds_iff.mp hv
  have zero (b) : B.height (p b) = 0 := sub_eq_zero.mpr (line b)
  let pick (b : Fin 5) (r s : ℝ) :=
    dist s (p b) < δ ∧ K.curve s ∈ A.P ∧ (b = i ∨ b = j → s = p b) ∧
      dist (scale B.F B.d n r⁻¹ (K.curve s)) (Q b) < ε
  have valid (b : Fin 5) : ∀ᶠ s in 𝓝 (p b), ∀ r : ℝ, r ≠ 0 →
      K.curve s ∈ A.P → (b = i ∨ b = j → s = p b) → B.height s = r * h b → pick b r s := by
    let f (s) := K.curve s + (h b - B.height s) • n
    have cf : Continuous f :=
      K.continuous.add ((continuous_const.sub B.continuous).smul continuous_const)
    have fe : f (p b) = Q b := by simp [f,Q,zero]
    have ev : ∀ᶠ s in 𝓝 (p b), dist (f s) (Q b) < ε :=
      Metric.tendsto_nhds.mp (show Tendsto f (𝓝 (p b)) (𝓝 (Q b)) by
        rw [← fe]; exact cf.tendsto _) ε he
    filter_upwards [Metric.ball_mem_nhds (p b) hd,ev] with s near res r hr inP fix eq
    refine ⟨near,inP,fix,?_⟩
    have eq' : scale B.F B.d n r⁻¹ (K.curve s) = f s := by
      change K.curve s + ((r⁻¹ - 1)*B.height s) • n =
        K.curve s + (h b - B.height s) • n
      rw [eq,sub_mul,one_mul,inv_mul_cancel_left₀ hr]
    rwa [eq']
  have joint : ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → ∀ b, b ≠ k → ∃ s, pick b r s := by
    have all : ∀ᶠ r in 𝓝 (0:ℝ), ∀ b, b ≠ k → r ≠ 0 → ∃ s, pick b r s := by
      refine eventually_all.mpr fun b => ?_
      by_cases bk : b = k
      · exact Eventually.of_forall fun _ h => (h bk).elim
      by_cases fixed : b = i ∨ b = j
      · have hz : h b = 0 := fixed.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
        exact Eventually.of_forall fun r _ hr =>
          ⟨p b,(valid b).self_of_nhds r hr (plane b) (fun _ => rfl) (by rw [zero,hz,mul_zero])⟩
      have both := ac b bk (fun e => fixed (.inl e)) (fun e => fixed (.inr e))
      filter_upwards [B.small_values both _ (valid b) (h b)] with r hit _ hr
      obtain ⟨s,ok,inP,eq⟩ := hit
      exact ⟨s,ok r hr inP (fun e => (fixed e).elim) eq⟩
    exact all.mono fun _ resp hr b bk => resp b bk hr
  let good (r : ℝ) := r ≠ 0 ∧ ∀ b, b ≠ k → ∃ s, pick b r s
  have ready : ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
      ∃ r, good r ∧ pick k r s := by
    by_cases hk : h k = 0
    · have pos := joint.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      obtain ⟨r,all,hr⟩ := (pos.and self_mem_nhdsWithin).exists
      have rn : r ≠ 0 := (show 0 < r from hr).ne'
      let f (s) := scale B.F B.d n r⁻¹ (K.curve s)
      have cf : Continuous f :=
        K.continuous.add ((continuous_const.mul B.continuous).smul continuous_const)
      have fe : f (p k) = Q k := by
        change K.curve (p k) + ((r⁻¹ - 1)*B.height (p k)) • n = K.curve (p k) + h k • n
        rw [hk,zero,mul_zero]
      have ev : ∀ᶠ s in 𝓝 (p k), dist (f s) (Q k) < ε :=
        Metric.tendsto_nhds.mp (show Tendsto f (𝓝 (p k)) (𝓝 (Q k)) by
          rw [← fe]; exact cf.tendsto _) ε he
      filter_upwards [Metric.ball_mem_nhds (p k) hd,ev] with s ns ok inP _
      exact ⟨r,⟨rn,all rn⟩,ns,inP,fun e => (e.elim ki kj).elim,ok⟩
    have lim : Tendsto (fun s => B.height s / h k) (𝓝 (p k)) (𝓝 0) := by
      simpa only [zero,zero_div] using (B.continuous.tendsto (p k)).div_const (h k)
    filter_upwards [lim.eventually joint,valid k] with s all ok inP nz
    have rn := div_ne_zero (sub_ne_zero.mpr nz) hk
    exact ⟨_,⟨rn,all rn⟩,ok _ rn inP (fun e => (e.elim ki kj).elim) (div_mul_cancel₀ _ hk).symm⟩
  filter_upwards [ready] with s step inP nz
  obtain ⟨r,⟨rn,all⟩,pk⟩ := step inP nz
  have each (b) : ∃ u, pick b r u ∧ (b = k → u = s) := by
    by_cases bk : b = k
    · subst b; exact ⟨s,pk,fun _ => rfl⟩
    obtain ⟨u,h⟩ := all b bk
    exact ⟨u,h,fun e => (bk e).elim⟩
  choose v vh vk using each
  exact ⟨r,v,rn,U' ((dist_pi_lt_iff hd).mpr fun b => (vh b).1),
    (vh i).2.2.1 (.inl rfl),(vh j).2.2.1 (.inr rfl),vk k rfl,fun b => (vh b).2.1,
    V' ((dist_pi_lt_iff he).mpr fun b => (vh b).2.2.2)⟩

end
end Tame.Ray.Box.ScaleArray.Cluster.Lateral
