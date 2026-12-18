module

public import TubeParam

@[expose] public section

/-! The local rules for the edges assemble into finite affine formulas in
the unwrapped time and the two transverse coordinates. Every edge has its
own finite index type, so the global index is their disjoint union. -/
namespace Tame.Tubular
open Set Function WeakSakuma WeakSakuma.Radial
noncomputable section

theorem formulas {n : ℕ} [NeZero n] {v : Fin n → Space} (D : Framing v)
    (e : Space ≃ₗ[ℝ] R3) (r : ℝ) (F : Domain → R3)
    (eq : ∀ i : Fin n, ∀ s : ℝ, s ∈ Icc 0 1 → ∀ p : Plane, ‖p‖ ≤ 2 →
      F (modOne (((i.val : ℝ) + s) / (n:ℝ)),p) = e (D.chart i (s,r • p))) :
    ChartFormulas F := by
  have all (L : R3 →ₗ[ℝ] ℝ) : ChartCoordinate (fun x => L (F x)) := by
    choose J hJ c l a b h using fun i => D.chart_rule i (L.comp e.toLinearMap)
    letI : ∀ i, Finite (J i) := hJ
    refine ⟨Σ i, J i, inferInstance, fun j => c j.1 j.2 - l j.1 j.2 * (j.1.val : ℝ),
      fun j => l j.1 j.2 * (n : ℝ), fun j => a j.1 j.2 * r, fun j => b j.1 j.2 * r,
      fun t ht ht' p hp => ?_⟩
    obtain ⟨i,s,hs,he⟩ := segment (n:=n) t ⟨ht,ht'⟩
    obtain ⟨j,hj⟩ := h i s (r * p.1) (r * p.2)
    refine ⟨⟨i,j⟩,?_⟩
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have st : s = (n:ℝ) * t - (i.val : ℝ) := by
      have hh := (div_eq_iff hn).mp he
      linarith
    have ff : F (modOne t,p) = e (D.chart i (s,r • p)) := by
      rw [← he,eq i s hs p (hp.trans one_le_two)]
    change L (F (modOne t,p)) = c i j - l i j * (i.val : ℝ) +
      l i j * n * t + a i j * r * p.1 + b i j * r * p.2
    change L (e (D.chart i (s,r • p))) = c i j + l i j * s +
      a i j * (r * p.1) + b i j * (r * p.2) at hj
    rw [ff,hj,st]
    ring
  exact ⟨all (LinearMap.fst ℝ ℝ Plane),
    all ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane)),
    all ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ Plane))⟩

end
end Tame.Tubular

