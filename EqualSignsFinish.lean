module

public import EqualTaperOriginal
public import EqualSignsCompact
public import StrongAnchorPatch
public import StrongFieldMix

@[expose] public section

/-!
# The two displacements on a fixed patch

A hit at zero second amplitude forces every corrected height to vanish.
The cutoff is therefore one, and the four vertices belong to the
original section. The opposing displacement now excludes all positive
amplitudes in a neighborhood of this record.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I V : Set Space} (D : ConeTest K)
    {U Z V₀ : Set FourPoints} {α γ : FourPoints → ℝ} {r : Space → ℝ}

def exactZone (E : PlaneEquation P) (I : Set Space) (V₀ : Set FourPoints) :
    Set (TestPoint D.τ) :=
  {z | vertices K D.w z.1 ∈ V₀ ∧ ∀ f : Space → ℝ, (∀ y ∈ I, f y = 0) →
    D.AdjustedHits E.n (fun _ => f) (fun _ _ => 0) 1 z →
    ∀ i, D.heights E (fun _ => f) z i = 0}

theorem patch_zero (E : PlaneEquation P) (patch : AnchorPatch D P I V U Z α)
    (fix : ∀ y ∈ I, r y = 0)
    (extra : ∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0)
    (out : ∀ y ∈ range K.curve, y ∉ V → r y = 0)
    (one : ∀ v ∈ V₀, (∀ j, v j ∈ V) → γ v = 1)
    {z : TestPoint D.τ} (here : vertices K D.w z.1 ∈ Z) (ok : z ∈ D.exactZone E I V₀)
    (hit : D.AdjustedHits E.n (fun _ y => γ (vertices K D.w z.1) * r y)
      (D.oppField E) 0 z) : ∀ j, vertices K D.w z.1 j ∈ I := by
  let v := vertices K D.w z.1
  have zero := ok.2 (fun y => γ v * r y) (fun y hy => by simp only [fix y hy,mul_zero])
    ⟨by simpa only [smul_zero,zero_smul] using hit.red,
     by simpa only [smul_zero,zero_smul] using hit.blue⟩
  have h (j : Fin 4) : E.H (v j) - E.d + γ v * r (v j) = 0 := by
    fin_cases j
    · exact zero 4
    · exact zero 1
    · exact zero 3
    exact zero 2
  have ran (j : Fin 4) : v j ∈ range K.curve := by
    fin_cases j <;> exact mem_range_self _
  have inside (j : Fin 4) : v j ∈ V := by
    by_contra bad
    apply patch.clear v here j (ran j) bad
    rw [E.plane]
    exact sub_eq_zero.mp (by simpa only [out _ (ran j) bad,mul_zero,add_zero] using h j)
  intro j
  by_contra bad
  apply extra _ (inside j) (ran j) bad
  simpa only [one v ok.1 inside,one_mul] using h j

theorem eliminate_patch (E : PlaneEquation P) (patch : AnchorPatch D P I V U Z α)
    (sec : SectionInterval K P I) (reg : D.Regular)
    (records : ∀ x : D.S, (D.base x).val ∈ labelFrames (P,I,I) →
      WithinIntervals K D.w x.val.1 I I ∧ (∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs x.val) P)
    (ov : IsOpen V) (iv : I ⊆ V) (ov₀ : IsOpen V₀)
    (fix : ∀ y ∈ I, r y = 0)
    (extra : ∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0)
    (start : ∀ {t}, (∃ s > t, ∀ u ∈ Icc t s, K.curve u ∈ I) →
      ∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v))
    (stop : ∀ {t}, (∃ s < t, ∀ u ∈ Icc s t, K.curve u ∈ I) →
      ∀ᶠ v in 𝓝 t, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0)
    (out : ∀ y ∈ range K.curve, y ∉ V → r y = 0)
    (one : ∀ v ∈ V₀, (∀ j, v j ∈ V) → γ v = 1)
    {F : ℝ → Field}
    (cf : ∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2))
    (hit : ∀ e z, z ∈ D.shifted (F e) 1 →
        D.AdjustedHits E.n (fun _ y => γ (vertices K D.w z.1) * r y)
          (D.oppField E) (γ (vertices K D.w z.1)*e) z)
    (ok : ∀ z ∈ D.shifted (F 0) 1, vertices K D.w z.1 ∈ U → z ∈ D.exactZone E I V₀) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < e → ∀ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∉ Z := by
  apply D.positive_near F cf patch.compact.isClosed
  intro x hx here
  have good := ok x hx (patch.sub here)
  have zero := hit 0 x hx
  rw [mul_zero] at zero
  have inside := D.patch_zero E patch fix extra out one here good zero
  have real : x ∈ D.S := D.original hx zero (fun i => by simp only [fix _ (inside i),mul_zero])
  let w : D.S := ⟨x,real⟩
  obtain ⟨arc,on,_⟩ := records w (labelFrames_common.mpr inside)
  have no := D.no_adjusted_near (x := w) E sec reg inside on arc fix start stop
  have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
    (vertices_continuous K D.w).comp continuous_fst
  have all : ∀ᶠ z in 𝓝 x, ∀ j, vertices K D.w z.1 j ∈ V :=
    eventually_all.mpr fun j =>
      (((continuous_apply j).comp cv).tendsto x).eventually
        (eventually_mem_set.mpr (ov.mem_nhds (iv (inside j))))
  filter_upwards [all,(cv.tendsto x).eventually (eventually_mem_set.mpr (ov₀.mem_nhds good.1)),
    no] with z hz near forbid e he bad
  apply forbid e he
  simpa only [one _ near hz, one_mul] using hit e z bad

end
end Tame.Ray.Box.ConeTest
