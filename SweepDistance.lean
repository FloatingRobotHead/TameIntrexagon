module

public import SweepDistanceSample
public import HitTargets

@[expose] public section

/-!
# A continuous station threshold on actual records

At the outer limit the two model parameters become small uniformly in
the middle index. At the inner limit the test errors become small. Thus
distance from W estimates the station for either colour, uniformly for
all records of a late test.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem sweep_gap {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :
    (A.R 0).σ ≤ |A.mark z i - A.mark z (!i)| := by
  have sep : (A.R 0).σ ≤ |A.mark z false - A.mark z true| :=
    (A.control.common (cell m n k)).2.1.ge.trans z.property.2.2.1
  cases i
  · exact sep
  rw [abs_sub_comm]
  exact sep

theorem sweep_accuracy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, ∀ (z : (A.test m n k).S) (i : Bool),
      |A.mark z i - dist (A.hitPoint i z) (((A.test m n k).base z).val 2)| < ε := by
  obtain ⟨δ,hd,near⟩ := Split.sweep_sample K (A.R 0).hc he
  filter_upwards [A.p_zero.eventually_lt_const hd] with m hp n
  filter_upwards [A.errors_zero m n hd] with k err z i
  let D := A.test m n k
  let v := (D.base z).val
  let r := A.mark z i
  have real := (A.control.marked (cell m n k)).reg.real _ z.property
  have clear : 2*D.c < ahead (v 0) (v 1) (v 2) (direction K z.val.1.1) (leanU D.κ i) := by
    cases i
    · exact real.clearRed
    exact real.clearBlue
  have low : (A.R 0).c ≤ ‖vector (v 0) (v 1) (v 2) (leanU D.κ i)‖ := by
    have eq : D.c = (A.R 0).c := (A.control.common (cell m n k)).2.2.2.1
    rw [← eq]
    exact ((show D.c ≤ 2 * D.c from by linarith [D.hc]).trans clear.le).trans
      (ahead_le _ _ _ _ _ (direction_norm K D.ht z.val.1.1))
  have hv (j : Fin 4) : v j ∈ range K.curve :=
    ⟨_,six_frame K D.hw D.hs z.val.1 z.val.2.1 z.val.2.2.1 j⟩
  have hk : leanU D.κ i ∈ Icc (0:ℝ) 1 := by
    cases i
    · exact ⟨sub_nonneg.mpr D.κ.property.2,sub_le_self _ D.κ.property.1⟩
    exact D.κ.property
  have hs : side i ∈ Icc (-1:ℝ) 1 := by cases i <;> norm_num [side]
  have hr : r ∈ Icc 0 (lastStation K) := by
    cases i
    · exact real.redRange
    exact real.blueRange
  obtain ⟨pp,_,pm,bound,_⟩ := A.sizes m n
  have ep : |D.p| < δ := by
    rw [show D.p = A.p m from (A.params m n k).1,abs_of_pos pp]
    exact hp
  have em : |D.μ| < δ := by
    rw [show D.μ = A.μ m n from (A.params m n k).2.1,abs_of_pos pm]
    linarith only [pm,bound,hp]
  have hit : sample (A.R 0).c (v 0) (v 1) (v 2) (v 3) (leanU D.κ i) (side i)
      r D.p D.μ (D.E i z.val.1 r) = A.hitPoint i z := by
    rw [← show D.c = (A.R 0).c from (A.control.common (cell m n k)).2.2.2.1]
    cases i
    · simp only [r,sample,leanU,side,Bool.false_eq_true,↓reduceIte,model_red]
      exact real.fit.red
    simp only [r,sample,leanU,side,↓reduceIte,model_blue]
    exact real.fit.blue
  have estimate := near v hv _ hk _ hs _ hr low D.p D.μ _ ep em (err i z.val.1 r hr)
  rw [hit] at estimate
  exact estimate

theorem sweep_distance :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, ∀ P : Space,
      ∃ T₀ : (A.test m n k).B → ℝ, Continuous T₀ ∧
        ∀ (z : (A.test m n k).S) (i : Bool), A.hitPoint i z = P →
          |A.mark z i - T₀ ((A.test m n k).base z)| < (A.R 0).σ / 8 := by
  filter_upwards [A.sweep_accuracy (show 0 < (A.R 0).σ / 8 from
    div_pos A.control.pos.2.1 (by norm_num))] with m good n
  filter_upwards [good n] with k acc P
  refine ⟨fun b => dist P (b.val 2),continuous_const.dist
    ((continuous_apply _).comp continuous_subtype_val),?_⟩
  rintro z i rfl
  exact acc z i

/-- The three hits have positive separation in space, including the pair
of the same colour. The latter pair can be on different records. -/
theorem sweep_separation :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
      ∀ (p z : (A.test m n k).S) (rev : Bool),
        (A.test m n k).base p = (A.test m n k).base z →
        A.mark p rev + (A.R 0).σ ≤ A.mark z (!rev) →
        A.mark z (!rev) + (A.R 0).σ ≤ A.mark z rev →
        (A.R 0).σ / 2 ≤ dist (A.hitPoint rev p) (A.hitPoint (!rev) z) ∧
        (A.R 0).σ / 2 ≤ dist (A.hitPoint (!rev) z) (A.hitPoint rev z) ∧
        (A.R 0).σ ≤ dist (A.hitPoint rev p) (A.hitPoint rev z) := by
  filter_upwards [A.sweep_accuracy (show 0 < (A.R 0).σ / 8 from
    div_pos A.control.pos.2.1 (by norm_num))] with m good n
  filter_upwards [good n] with k acc p z rev common left right
  have hp := acc p rev
  rw [common] at hp
  have h₁ := (abs_lt.mp hp).1
  have h₂ := abs_lt.mp (acc z (!rev))
  have h₃ := (abs_lt.mp (acc z rev)).2
  let W := ((A.test m n k).base z).val 2
  have lower (a b : Space) : dist b W - dist a W ≤ dist a b := by
    rw [dist_comm a b]
    exact (le_abs_self _).trans (abs_dist_sub_le _ _ _)
  have pos := A.control.pos.2.1
  refine ⟨le_trans ?_ (lower _ _),le_trans ?_ (lower _ _),le_trans ?_ (lower _ _)⟩ <;>
    dsimp only [W] <;> linarith only [h₁,h₂.1,h₂.2,h₃,left,right,pos]

end
end Tame.Ray.Box.ScaleArray
