module

public import RegularRelative
public import RegularGrid
public import RegularChords
public import GridLip
public import CurveInterpolation

@[expose] public section

/-!
# Ambient polygonal approximation for regular curves

Every sufficiently fine uniform inscribed polygon is the image of the
given parametrized curve by an ambient isotopy. We use a small Lipschitz
extension of the displacement, with a linear time parameter.
-/
namespace Tame
open Set Function Filter
open scoped NNReal
noncomputable section

variable {K : Knot}

theorem Grid.fine_interpolation (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) {L : ℝ} (pos : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
      dist (interp K (n+3) x - K.curve x) (interp K (n+3) y - K.curve y) ≤
        L * dist (K.curve x) (K.curve y) := by
  obtain ⟨c,hc,chords⟩ := regular_chords h nz
  let ε := L*c/2
  obtain ⟨δ,hd,linear⟩ := regular_linear h (ε := ε) (by unfold ε; positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop m] with n hn
  let N : ℝ := n+3
  have hN : 0 < N := by unfold N; positivity
  have fin : 1/N ≤ δ := by
    rw [div_le_iff₀ hN, mul_comm, ← div_le_iff₀ hd]
    have mn : (m : ℝ) ≤ n := by exact_mod_cast hn
    unfold N
    linarith
  let f (u : ℝ) := interp K N (u/N) - K.curve (u/N)
  have bound (i : ℤ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (f (i+s)) (f (i+t)) ≤ 2*ε/N * |s-t| := by
    obtain ⟨v,lin⟩ := linear ((i:ℝ)/N) ((i+1:ℝ)/N)
      (div_le_div_of_nonneg_right (by linarith) hN.le)
      (by rw [show (i+1:ℝ)/N-i/N = 1/N by ring]; exact fin)
    exact cell_error hN i lin s hs t ht
  apply regular_relative (periodic K n) chords pos.le
  intro x y
  have q := grid_lip f (2*ε/N) bound (x*N) (y*N)
  dsimp only [f] at q
  rw [mul_div_cancel_right₀ _ hN.ne',mul_div_cancel_right₀ _ hN.ne',
    ← sub_mul,abs_mul,abs_of_pos hN] at q
  exact q.trans_eq (by unfold ε; field_simp)

theorem displacement_isotopy {P : ℝ → Space} {L : ℝ≥0}
    (hc : lipschitzExtensionConstant Space * L < 1)
    (lip : ∀ x y : ℝ, dist (P x - K.curve x) (P y - K.curve y) ≤
      (L : ℝ) * dist (K.curve x) (K.curve y)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 (K.curve x) = P x) := by
  let d := fun z => P (invFun K.curve z) - K.curve (invFun K.curve z)
  have de (x : ℝ) : d (K.curve x) = P x - K.curve x := by
    apply dist_le_zero.mp
    refine (lip _ _).trans ?_
    rw [invFun_eq (show K.curve x ∈ range K.curve from mem_range_self x),dist_self,mul_zero]
  have hd : LipschitzOnWith L d (range K.curve) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [de,de]
    exact lip x y
  obtain ⟨g,hg,agree⟩ := hd.extend_finite_dimension
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hc hg
  refine ⟨H,cf,ci,fun x => by simp [eq],fun x => ?_⟩
  rw [eq,← agree (mem_range_self x),de]
  simp

def PolygonalByIsotopy (K : Knot) : Prop :=
  ∃ (n : ℕ) (v : Fin (n+3) → Space), Injective (polygonMap v) ∧
    AmbientIsotopic (range K.curve) (range (polygonMap v))

theorem PolygonalByIsotopy.tame (p : PolygonalByIsotopy K) : IsTame K := by
  obtain ⟨n,v,inj,H,_,_,_,e⟩ := p
  exact ⟨n,v,H 1,inj,e⟩

theorem regular_grid_isotopy (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 (K.curve x) = Grid.interp K (n+3) x) := by
  let C := lipschitzExtensionConstant Space
  have hC : 0 < C+1 := by positivity
  let L := (C+1)⁻¹
  have pos : 0 < L := inv_pos.mpr hC
  have small : C * L < 1 := by
    calc
      _ < (C+1)*L := mul_lt_mul_of_pos_right (by simp) pos
      _ = 1 := mul_inv_cancel₀ hC.ne'
  filter_upwards [Grid.fine_interpolation h nz (L := (L:ℝ)) (by exact_mod_cast pos)] with n hn
  exact displacement_isotopy small hn

theorem regular_polygon (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) : PolygonalByIsotopy K := by
  obtain ⟨n,H,cf,ci,id0,ag⟩ := (regular_grid_isotopy h nz).exists
  obtain ⟨v,inj,e⟩ := grid_polygon (K := K) (n := n) _
    (Grid.cell K (by positivity)) (H 1) ag
  exact ⟨n,v,inj,H,cf,ci,id0,e⟩

theorem regular_tame (h : ContDiff ℝ 1 K.curve)
    (nz : ∀ x, deriv K.curve x ≠ 0) : IsTame K :=
  (regular_polygon h nz).tame

end
end Tame
