module

public import MarkerIntervals

@[expose] public section

/-!
# Opposite departures in the coincident interval case

The signed row convention is that of Tame.Model. Column indices are
V,U,Z,W,A,D. Once Z,A,D are inactive and W has no negative displacement,
any record with blue negative and red larger than blue forces U positive
and V negative. The witness (1,-1) suffices. No sign condition on U is
required in advance.
-/
namespace Tame.Model

variable {f : Fin 6 → ℝ × ℝ} {h : Fin 6 → ℝ}

theorem Sectors.coincident (sec : Sectors f) (z : h 2 = 0) (a : h 4 = 0)
    (d : h 5 = 0) (w : 0 ≤ h 3) (blue : row (fun i => (f i).2) h < 0)
    (gap : row (fun i => (f i).2) h < row (fun i => (f i).1) h) :
    0 < h 1 ∧ h 0 < 0 := by
  simp only [row,z,a,d,sec.Vy,mul_zero,neg_zero,zero_mul,add_zero,sub_zero] at blue gap
  have u : 0 < h 1 := by
    by_contra! bad
    linarith only [blue,mul_nonpos_of_nonneg_of_nonpos sec.Uy.le bad,
      mul_nonneg (sec.first 3).2.1 w]
  refine ⟨u,?_⟩
  by_contra! bad
  have order : (f 1).2 < (f 1).1 := by linarith only [sec.Uy,sec.U]
  linarith only [gap,mul_lt_mul_of_pos_right order u,
    mul_le_mul_of_nonneg_right sec.Wlo.le w,mul_nonneg sec.Vx.le bad]

theorem Sectors.opposite (sec : Sectors f) (z : h 2 = 0) (a : h 4 = 0)
    (d : h 5 = 0) (opp : h 1 ≤ 0 ∧ 0 ≤ h 3) :
    0 ≤ row (fun i => (f i).2) h := by
  simp only [row,z,a,d,sec.Vy,mul_zero,neg_zero,zero_mul,add_zero,sub_zero]
  linarith only [mul_nonpos_of_nonneg_of_nonpos sec.Uy.le opp.1,
    mul_nonneg (sec.first 3).2.1 opp.2]

end Tame.Model

namespace Tame.Triangle
open Set Filter Topology
/-- A height coefficient must use a side actually accessible on the knot. -/
def AllowedHeights (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (τ h : Fin 6 → ℝ) : Prop :=
  ∀ i, h i ≠ 0 → ∃ᶠ x in 𝓝 (τ i), 0 < (H (K.curve x)-d)*h i

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
  {τ h : Fin 6 → ℝ} {f : Fin 6 → ℝ × ℝ}

theorem AllowedHeights.inactive (ok : AllowedHeights K H d τ h) {i : Fin 6}
    (flat : ∀ᶠ x in 𝓝 (τ i), H (K.curve x) = d) : h i = 0 := by
  by_contra ne
  obtain ⟨x,pos,eq⟩ := ((ok i ne).and_eventually flat).exists
  simp only [eq,sub_self,zero_mul,lt_self_iff_false] at pos

theorem AllowedHeights.nonneg (ok : AllowedHeights K H d τ h) {i : Fin 6}
    (above : ∀ᶠ x in 𝓝 (τ i), d ≤ H (K.curve x)) : 0 ≤ h i := by
  apply le_of_not_gt
  intro neg
  obtain ⟨x,pos,hx⟩ := ((ok i neg.ne).and_eventually above).exists
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) neg.le)

/-- The same deduction works for all signed displacement vectors with
negative second entry strictly smaller than the first. -/
theorem coincident_signs (ok : AllowedHeights K H d τ h) (sec : Model.Sectors f)
    (flat : ∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → ∀ᶠ x in 𝓝 (τ i), H (K.curve x) = d)
    (above : ∀ᶠ x in 𝓝 (τ 3), d ≤ H (K.curve x))
    (blue : Model.row (fun i => (f i).2) h < 0)
    (gap : Model.row (fun i => (f i).2) h < Model.row (fun i => (f i).1) h) :
    (∃ᶠ x in 𝓝 (τ 1), d < H (K.curve x)) ∧ (∃ᶠ x in 𝓝 (τ 0), H (K.curve x) < d) := by
  obtain ⟨u,v⟩ := sec.coincident (ok.inactive (flat 2 (by decide)))
    (ok.inactive (flat 4 (by decide))) (ok.inactive (flat 5 (by decide)))
    (ok.nonneg above) blue gap
  constructor
  · refine (ok 1 u.ne').mono fun x hx => ?_
    exact sub_pos.mp (pos_of_mul_pos_left hx u.le)
  · refine (ok 0 v.ne).mono fun x hx => ?_
    apply lt_of_not_ge
    exact fun bad => hx.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bad) v.le)

theorem coincident_near {m : ℝ} {M : Space}
    {p : Fin 5 → ℝ} {s : ℕ → Fin 5 → ℝ} {r y : ℕ → Fin 6 → ℝ}
    {F : ℕ → Fin 6 → ℝ × ℝ}
    (order : FiveOrder p) (ap : Approximable K H d M p 0 1)
    (conv : Tendsto s atTop (𝓝 p))
    (pu : ∀ᶠ n in atTop, H (K.curve (s n 0)) = d)
    (pv : ∀ᶠ n in atTop, H (K.curve (s n 1)) = d)
    (recurring : ∃ᶠ n in atTop,
      s n 0 = r n 1 ∧ s n 1 = r n 0 ∧ AllowedHeights K H d (r n) (y n) ∧
      Model.Sectors (F n) ∧
      (∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → ∀ᶠ x in 𝓝 (r n i), H (K.curve x) = d) ∧
      (∀ᶠ x in 𝓝 (r n 3), d ≤ H (K.curve x)) ∧
      Model.row (fun i => (F n i).1) (y n) = 1 ∧ Model.row (fun i => (F n i).2) (y n) = -1)
    (loc : m ∈ uIoo (p 1) (p 2)) (above : d < H (K.curve m)) :
    HasTrefoilHexagon K := by
  by_contra no
  refine above.not_ge ((arm_restriction no).near order ap conv pu pv ?_ m loc)
  refine recurring.mono fun n recn => ?_
  obtain ⟨u,v,ok,sec,flat,side,red,blue⟩ := recn
  rw [u,v]
  exact coincident_signs ok sec flat side (by rw [blue]; norm_num)
    (by rw [red,blue]; norm_num)

end Tame.Triangle
