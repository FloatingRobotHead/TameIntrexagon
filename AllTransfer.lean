module

public import Retrim
public import WideReach
public import SquarePin

@[expose] public section

/-!
# A common perturbation on all boxes

Specify the perturbation on the first box. To evaluate it elsewhere, clamp
the two physical gaps to that box. Matching physical data therefore give the
same perturbation in every box, even outside the first box. Capture at a
target level permits exact transfer of all the raw equations into its box.
-/

namespace Tame.Ray.Box
open Set Split
noncomputable section

theorem retrim_self {τ w : ℝ} (hs : w < 1/2) (x : FrameBase τ) :
    retrim hs w x = x := by
  refine Prod.ext rfl ?_
  funext i
  have g := retrim_gap hs (gap_mem hs x) i
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel g))

theorem extend_errors {K : Knot} {τ σ c p μ ρ δ ν H : ℝ} {κ : Time}
    {lo W : ℕ → ℝ} {C : ℕ → Bool → FrameBase τ → ℝ} {E₀ : Errors τ}
    (hw : ∀ k, 0 < W k) (hs : ∀ k, W k < 1/2)
    (capture : ∀ k, Captures K τ (lo k) H (W k))
    (bc : ∀ k i x, C k i x ∈ Icc (3/4 : ℝ) (5/4))
    (compat : ∀ a b (x y : FrameBase τ), x.1 = y.1 →
      (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y)
    (ce : ∀ i, Continuous (E₀ i).uncurry)
    (se : ∀ i d u, E₀ i (topEdge d,u) = E₀ i (bottom d,u))
    (be : ∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E₀ i x r‖ < ν) :
    ∃ E : ℕ → Errors τ, E 0 = E₀ ∧
      (∀ k i, Continuous (E k i).uncurry) ∧
      (∀ k i d u, E k i (topEdge d,u) = E k i (bottom d,u)) ∧
      (∀ k i x, ∀ r ∈ Icc 0 (lastStation K), ‖E k i x r‖ < ν) ∧
      let S := fun k l => RawTest K (hw k) (hs k) ρ σ c δ p μ κ (E k) (C k) l
      ∀ a b l, l ∈ levelsIn (lo b) H → ∀ z ∈ S a l,
        ∃ z' ∈ S b l, vertices K (W b) z'.1 = vertices K (W a) z.1 := by
  let E : ℕ → Errors τ := fun k i x => E₀ i (retrim (hs 0) (W k) x)
  refine ⟨E,?_,?_,?_,fun k i x => be i _,?_⟩
  · funext i x
    exact congrArg (E₀ i) (retrim_self (hs 0) x)
  · intro k i
    exact (ce i).comp (((retrim_continuous (hs 0) (W k)).comp continuous_fst).prodMk
      continuous_snd)
  · intro k i d u
    obtain ⟨u',t,b⟩ := retrim_seam (hs 0) (W k) d u
    unfold E
    rw [t,b,se]
  intro S a b l hl z hz
  have mem (i) : gap (W a) z.1 i ∈ Icc (W b) (1-W b) := by
    apply capture b (hw a) (hs a) z.1 i _ (bc a i z.1)
    rw [hz.1 i]
    exact hl i
  let y := retrim (hs b) (W a) z.1
  have gy : ∀ i, gap (W b) y i = gap (W a) z.1 i := retrim_gap (hs b) mem
  have eq : retrim (hs 0) (W b) y = retrim (hs 0) (W a) z.1 :=
    retrim_congr (hs 0) rfl gy
  have ee (i r) : E b i y r = E a i z.1 r := by
    unfold E
    rw [eq]
  exact ⟨(y,z.2),raw_retrim (hw b) (hs b) hz mem (compat b a y z.1 rfl gy) ee⟩

end
end Tame.Ray.Box
