module

public import SweepStraightSlice
public import SweepFixedSlice

@[expose] public section

/-!
# Strict pentagons from the paired indices on a straight axis

Use the limiting middle hit itself as E. The auxiliary point approaches
E through the open segment EP. To retain the rear crossing, center the
compact crossing argument at E instead of P.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Triangle
noncomputable section
variable {α : Type*} {color : ℕ → α} {a : α} {μ : ℕ → ℝ} {i k : ℕ → ℕ}
    {g : ℕ} {d : ℝ} {C : Set Space} {P Q₀ G₀ M : Space} {Q G : ℕ → Space}
    {H l x : Space →ₗ[ℝ] ℝ} {b : ℝ}

set_option maxHeartbeats 650000 in
theorem straight_pentagons
    (pair : SpacedPairs color μ (fun n => slope l x P (Q n))
      (fun n => slope l x P (G n)) i k a g d)
    (off : H M ≠ b) (hp : H P = b) (plane : ∀ F ∈ C, H F = b)
    (on : ∀ᶠ n in atTop, H (Q (k n)) = b ∧ H (G (i n)) = b)
    (cc : IsCompact C) (conn : IsPreconnected C)
    (straddle : (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)))
    (behind : ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0)
    (cq : Tendsto (Q ∘ k) atTop (𝓝 Q₀)) (cg : Tendsto (G ∘ i) atTop (𝓝 G₀))
    (aq : x (Q₀-P) = 0) (ag : x (G₀-P) = 0)
    (hv : 0 < l (Q₀-P)) (ht : l (Q₀-P) < l (G₀-P)) :
    ∀ᶠ n in atTop, ∃ F ∈ C, Triangle.StrictAt ![Q₀,Q (k n),F,G (i n),P] M := by
  have he : H Q₀ = b :=
    tendsto_nhds_unique_of_eventuallyEq ((H.continuous_of_finiteDimensional.tendsto _).comp cq)
      tendsto_const_nhds (on.mono fun _ h => h.1)
  have sx (F : Space) : x (F-Q₀) = x (F-P) := by
    rw [map_sub,map_sub,sub_eq_zero.mp ((map_sub x _ _).symm.trans aq)]
  have sl (F : Space) : l (F-Q₀) = l (F-P) - l (Q₀-P) := by
    simp only [map_sub]
    ring
  have across : (∃ A ∈ C, x (A-Q₀) < 0) ∧ (∃ B ∈ C, 0 < x (B-Q₀)) := by
    simpa only [sx] using straddle
  have rear (F : Space) (hF : F ∈ C) (h : x (F-Q₀) = 0) : l (F-Q₀) < 0 := by
    rw [sl]
    exact sub_neg.mpr ((behind F hF ((sx F).symm.trans h)).trans hv)
  have meet := crossing_near cc conn across rear ((sx G₀).trans ag)
    (show 0 < l (G₀-Q₀) by rw [sl]; exact sub_pos.mpr ht)
  let v n := l (Q n-P)
  let t n := l (G n-P)
  have cl := l.continuous_of_finiteDimensional
  have cv : Tendsto (v ∘ k) atTop (𝓝 (l (Q₀-P))) := (cl.tendsto _).comp (cq.sub_const P)
  have ct : Tendsto (t ∘ i) atTop (𝓝 (l (G₀-P))) := (cl.tendsto _).comp (cg.sub_const P)
  obtain ⟨y,cy,small,slice⟩ := pair.slice hv ht cv ct
  let u n := y n / l (Q₀-P)
  let Y n := u n • Q₀ + (1-u n) • P
  have toOne : Tendsto u atTop (𝓝 1) := by
    simpa only [div_self hv.ne'] using cy.div_const (l (Q₀-P))
  have toE : Tendsto Y atTop (𝓝 Q₀) := by
    simpa only [sub_self,zero_smul,one_smul,add_zero] using
      (toOne.smul_const Q₀).add ((toOne.const_sub 1).smul_const P)
  have atY := (toE.prodMk_nhds cg).eventually meet
  filter_upwards [slice,on,atY] with n hs sides cross
  obtain ⟨F,hF,line,le⟩ := cross
  change l (F-Q₀) < l (Y n-Q₀) at le
  rw [sl,sl] at le
  have hu : u n ∈ Ioo (0:ℝ) 1 := ⟨div_pos hs.1 hv,(div_lt_one hv).mpr (small n)⟩
  have sep : Y n - P = u n • (Q₀-P) := by unfold Y; module
  have long : l (Y n-P) = y n := by rw [sep,map_smul,smul_eq_mul]; exact div_mul_cancel₀ _ hv.ne'
  have lat : x (Y n-P) = 0 := by rw [sep,map_smul,aq,smul_zero]
  refine ⟨F,hF,sweep_cross (l := l) (x := x) (Y := Y n) (E := Q₀) (P := P) (Q := Q (k n)) (F := F) (G := G (i n))
    off he sides.1 (plane F hF) sides.2 hp hu rfl line (by linarith only [le])
      ?_ hs.2.2.1 hs.2.2.2.1 ?_⟩
  · rw [long]
    exact hs.2.1
  rw [long,lat]
  exact hs.2.2.2.2

end
end Tame.Ray.Box.ScaleArray.Sweep
