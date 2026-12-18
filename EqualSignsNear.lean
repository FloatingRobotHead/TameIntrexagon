module

public import EqualSignsSparse

@[expose] public section

/-!
# Opposing signs exclude the second displacement

On one ordering of the common interval the second coordinate is
nonnegative. On the other ordering the first coordinate is nonpositive.
The same inequalities hold near the record at every positive amplitude.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space}
    (D : ConeTest K) {x : D.S}

def oppField (E : PlaneEquation P) : Field :=
  fun i y => ((if i then (-1:ℝ) else 1) * D.scale i y.1 y.2) • E.n

theorem oppField_cont (E : PlaneEquation P) (i : Bool) : Continuous (D.oppField E i) :=
  (continuous_const.mul (D.scale_cont i)).smul continuous_const

private theorem opp_target (E : PlaneEquation P) (x : D.S) :
    ∀ᶠ z in 𝓝 x.val, D.target E.H (D.oppField E) z = (1,-1) := by
  filter_upwards [((D.distAt_cont false).tendsto _).eventually_ne (D.distAt_ne _ x.property),
    ((D.distAt_cont true).tendsto _).eventually_ne (D.distAt_ne _ x.property)] with z a b
  apply Prod.ext
  · change E.H ((1 * D.distAt false z) • E.n) / D.distAt false z = 1
    rw [map_smul,smul_eq_mul,E.normalized,mul_one,one_mul,div_self a]
  change E.H ((-1 * D.distAt true z) • E.n) / D.distAt true z = -1
  rw [map_smul,smul_eq_mul,E.normalized,mul_one,mul_div_cancel_right₀ _ b]

private def rawCols (z : TestPoint D.τ) :=
  Model.changed D.p (D.distAt false z) (D.distAt true z) (D.sample false z) (D.sample true z)

private theorem sectors_near (reg : D.Regular) (x : D.S) :
    ∀ᶠ z in 𝓝 x.val, Model.Sectors (D.rawCols z) := by
  refine Model.Sectors.stable (F := D.rawCols) (reg.real _ x.property).fit.sectors
    ?_ (fun _ => rfl) (fun _ => rfl)
  intro i
  have a := D.distAt_ne false x.property
  have b := D.distAt_ne true x.property
  have hc : ContinuousAt (fun z : ℝ × ℝ × Model.Point × Model.Point =>
      Model.changed D.p z.1 z.2.1 z.2.2.1 z.2.2.2 i)
      (D.distAt false x.val,D.distAt true x.val,D.sample false x.val,D.sample true x.val) := by
    fin_cases i <;> simp [Model.changed] <;> fun_prop (disch := simp [a,b])
  exact hc.tendsto.comp (((D.distAt_cont false).tendsto _).prodMk_nhds
    (((D.distAt_cont true).tendsto _).prodMk_nhds
      (((D.sample_cont false).tendsto _).prodMk_nhds ((D.sample_cont true).tendsto _))))

private theorem incompatible {f : Fin 6 → ℝ × ℝ} {h : Heights} (sec : Model.Sectors f)
    (hu : h 1 ≤ 0) (hz : h 2 ≤ 0) (hw : 0 ≤ h 3) (ha : 0 ≤ h 4)
    (flat : (h 2 = 0 ∧ h 4 = 0 ∧ h 5 = 0) ∨ (h 0 = 0 ∧ h 1 = 0 ∧ h 3 = 0)) :
    mix (fun i => Model.orient i • f i) h ≠ (1,-1) := by
  intro bad
  rcases flat with ⟨z,a,d⟩|⟨v,u,w⟩
  · have eq : Model.row (fun i => (f i).2) h = -1 := by
      rw [Model.row_sum]
      exact congrArg Prod.snd bad
    simp only [Model.row,sec.Vy,z,a,d,neg_zero,mul_zero,zero_mul,add_zero,sub_zero] at eq
    linarith only [eq,mul_nonpos_of_nonneg_of_nonpos sec.Uy.le hu,
      mul_nonneg (sec.first 3).2.1 hw]
  have eq : Model.row (fun i => (f i).1) h = 1 := by
    rw [Model.row_sum]
    exact congrArg Prod.fst bad
  simp only [Model.row,sec.Dx,v,u,w,mul_zero,zero_mul,add_zero,sub_zero] at eq
  linarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sec.first 2).1 hz,
    mul_nonneg sec.Ax.le ha]

theorem no_adjusted_near (E : PlaneEquation P) (sec : SectionInterval K P I)
    (reg : D.Regular) (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (arc : WithinIntervals K D.w x.val.1 I I)
    {r : Space → ℝ} (fix : ∀ y ∈ I, r y = 0)
    (start : ∀ {t}, (∃ s > t, ∀ u ∈ Icc t s, K.curve u ∈ I) →
      ∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v))
    (stop : ∀ {t}, (∃ s < t, ∀ u ∈ Icc s t, K.curve u ∈ I) →
      ∀ᶠ v in 𝓝 t, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0) :
    ∀ᶠ z in 𝓝 x.val, ∀ e : ℝ, 0 < e →
      ¬ D.AdjustedHits E.n (fun _ => r) (D.oppField E) e z := by
  let t := timesOf D.hw D.hs x.val
  have hp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  have real := reg.real _ x.property
  have ord : StrictMono t := real.fit.order
  have au := ord (by decide : (0 : Fin 6) < 1)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have front : ∀ u ∈ Icc (t 0) (t 1), K.curve u ∈ I := arc false
  have rear : ∀ u ∈ Icc (t 3) (t 4), K.curve u ∈ I := arc true
  have startA := start ⟨_,au,front⟩
  have startW := start ⟨_,wz,rear⟩
  have stopU := stop ⟨_,au,front⟩
  have stopZ := stop ⟨_,wz,rear⟩
  have band := Common.either_band hp sec ord real.fit.width front rear
  filter_upwards [D.adjusted_mix E real (reg.interior _ x.property),D.inactive_zero E sec inside on,
    D.sectors_near reg x,D.opp_target E x,
    ((D.time_cont 1).tendsto x.val).eventually stopU,((D.time_cont 2).tendsto x.val).eventually stopZ,
    ((D.time_cont 3).tendsto x.val).eventually startW,((D.time_cont 4).tendsto x.val).eventually startA]
    with z hit zero sector target u zz w a e he bad
  have eq := hit _ _ _ he bad
  rw [target] at eq
  let h (j : Fin 6) := D.heights E (fun _ => r) z j / e
  apply incompatible (h := h) sector (div_nonpos_of_nonpos_of_nonneg u he.le)
    (div_nonpos_of_nonpos_of_nonneg zz he.le) (div_nonneg w he.le) (div_nonneg a he.le) _ eq
  have vanish (j : Fin 6) (off : K.curve (D.time x.val j) ∉ K.activeImage P) : h j = 0 := by
    unfold h
    rw [zero _ off r fix,zero_div]
  rcases band with b|b
  · left
    have no (j) := @Common.labels K P I t hp sec ord real.fit.width false b j
    exact ⟨vanish 2 (fun p => by have v := no 2 p; simp at v),
      vanish 4 (fun p => by have v := no 4 p; simp at v),
      vanish 5 (fun p => by have v := no 5 p; simp at v)⟩
  right
  have no (j) := @Common.labels K P I t hp sec ord real.fit.width true b j
  exact ⟨vanish 0 (fun p => by have v := no 0 p; simp at v),
    vanish 1 (fun p => by have v := no 1 p; simp at v),
    vanish 3 (fun p => by have v := no 3 p; simp at v)⟩

end
end Tame.Ray.Box.ConeTest
