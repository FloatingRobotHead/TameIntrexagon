module

public import ArcReplacement
public import ArcRatio
public import ArcLate

@[expose] public section

/-!
# Endpoint replacement at a sufficiently late stage

The transverse chord may converge to the axis. Its crossing station
still tends to the terminal station when the ratio of distances tends
to zero. Compactness transfers the strict bounds at limiting contacts
to every contact of a late arc, including its first and last.
-/
namespace Tame.Arc
open Set Filter Topology

private theorem moving_coord (K : Knot) (u : ℝ)
    {L : ℕ → Space →L[ℝ] ℝ} {L₀ : Space →L[ℝ] ℝ} (cL : Tendsto L atTop (𝓝 L₀))
    (z : ℝ) :
    Tendsto (fun p : ℕ × ℝ => L p.1 (K.curve p.2 - K.curve u)) (atTop ×ˢ 𝓝 z)
      (𝓝 (L₀ (K.curve z - K.curve u))) := by
  have ev : Continuous (fun q : (Space →L[ℝ] ℝ) × Space => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (ev.tendsto _).comp ((cL.comp tendsto_fst).prodMk_nhds
    (((K.continuous.tendsto z).comp tendsto_snd).sub_const (K.curve u)))

private theorem cross_equation {a b : ℝ} (pa : 0 < a) (nb : b < 0) (t s : ℝ) :
    let m := t - (t-s)/(a-b)*a
    (t-m)*b = (s-m)*a := by
  let c := (t-s)/(a-b)
  have eq : c*(a-b) = t-s := div_mul_cancel₀ _ (sub_pos.mpr (nb.trans pa)).ne'
  have hs : s - (t - c*a) = c*b := by linarith only [eq]
  change (t - (t - c*a))*b = (s - (t - c*a))*a
  rw [hs,sub_sub_cancel,mul_right_comm]

theorem asymptotic {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ : ℝ}
    {X F : ℕ → Space →L[ℝ] ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀)) (ct : Tendsto t atTop (𝓝 t₀))
    (cX : Tendsto X atTop (𝓝 X₀)) (cF : Tendsto F atTop (𝓝 F₀))
    (ends : ∀ i, Ends K H d w u (v i)) (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    (fv : ∀ i, F i (K.curve (v i)-K.curve u) = 1)
    (xv : ∀ i, X i (K.curve (v i)-K.curve u) = 0)
    (pr : ∀ i, 0 < X i (K.curve (r i)-K.curve u))
    (ns : ∀ i, X i (K.curve (s i)-K.curve u) < 0)
    (pt : ∀ i, 0 < X i (K.curve (t i)-K.curve u))
    (ratio : Tendsto (fun i => |X i (K.curve (t i)-K.curve u)| /
      |X i (K.curve (s i)-K.curve u)|) atTop (𝓝 0))
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u)) :
    HasTrefoilHexagon K := by
  let x := fun i z => X i (K.curve z - K.curve u)
  let f := fun i z => F i (K.curve z - K.curve u)
  let m := fun i => f i (t i) - (f i (t i)-f i (s i))/(x i (t i)-x i (s i))*x i (t i)
  have cm : Tendsto m atTop (𝓝 (F₀ (K.curve t₀ - K.curve u))) :=
    cross_limit (xT := fun i => x i (t i)) (xS := fun i => x i (s i))
      (fT := fun i => f i (t i)) (fS := fun i => f i (s i)) pt ns ratio
      ((moving_coord K u cF t₀).comp (tendsto_id.prodMk ct))
      ((moving_coord K u cF s₀).comp (tendsto_id.prodMk cs))
  have bound := late_contacts (x := x) (f := f) cr cs cm
    (moving_coord K u cX) (moving_coord K u cF) ok
  obtain ⟨i,contact,hm⟩ := (bound.and (cm.eventually_lt_const ht)).exists
  exact replacement (X := (X i).toLinearMap) (F := (F i).toLinearMap)
    (ends i) (ord i) (fv i) (xv i) (pr i) (ns i) (pt i) hm
    (cross_equation (pt i) (ns i) (f i (t i)) (f i (s i)))
    (fun z hz eq _ => contact z hz eq)

end Tame.Arc
