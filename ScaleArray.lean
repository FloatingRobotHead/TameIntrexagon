module

public import ConeEndpoints

@[expose] public section

/-!
# The three nested limits with all admitted signs

The common choices precede the displacement tests. Opposite scalar
requests produce two active contacts on the same record. Different
requests may and generally will select different records.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot}

structure ScaleArray (K : Knot) (L : Set (Set Space)) where
  H : ℝ
  pos : 0 < H
  small : H < 3/4
  R : ℕ → ConeTest K
  P : Set Space
  I : Set Space
  J : Set Space
  b : ∀ i, (R i).B
  control : Controlled (tripleLevels H) R (fun i => tripleLevels H i false) L
  pin : PinnedCone (tripleLevels H) R P I J b
  p : ℕ → ℝ
  μ : ℕ → ℕ → ℝ
  κ : ℕ → ℕ → ℝ
  params : ∀ m n k,
    let D := R (cell m n k)
    D.p = p m ∧ D.μ = μ m n ∧ D.κ.val = κ m n
  sizes : ∀ m n, 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
    0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2
  p_zero : Tendsto p atTop (𝓝 0)
  μ_zero : ∀ m, Tendsto (μ m) atTop (𝓝 0)
  gap_zero : ∀ m n, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε
  separate : ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
    Trimmed (R (cell m n k)) P I J (b (cell m n k))
  both : ∀ i, ∀ A : PlaneEquation P, (R i).Opposite (b i) A

theorem UniversalScales.array (h : UniversalScales K) {L : Set (Set Space)}
    (cl : L.Countable) : Nonempty (ScaleArray K L) := by
  obtain ⟨H,a,pos,small,ha,go⟩ := h
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms⟩ := triple_shapes ha
  obtain ⟨R,P,I,J,b,c,pin,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos) (array_tiny pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1) L cl
  refine ⟨⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,?_,?_,p0,μ0,fun m n _ he => c.short_front m n he,
    pin.trim c pos,pin.signs c.toSeries⟩⟩
  · intro m n k
    obtain ⟨hp,hm,hk⟩ := model (cell m n k)
    obtain ⟨ep,em,ek⟩ := params m n k
    exact ⟨hp.trans ep,hm.trans em,(congrArg Subtype.val hk).trans ek⟩
  intro m n
  obtain ⟨hp,hm,hk⟩ := params m n 0
  have ok := safe (cell m n 0)
  unfold Shape.Safe at ok
  rw [hp,hm,hk] at ok
  exact ⟨ok.1.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1.1,ks m n,ms m n⟩

namespace ScaleArray
variable {L : Set (Set Space)} (A : ScaleArray K L)

theorem front_zero (m n : ℕ) :
    Tendsto (fun k => (A.R (cell m n k)).level false) atTop (𝓝 0) := by
  simp only [A.control.levels,tripleLevels_first]
  exact pair_rate_tendsto A.H n

theorem rear_zero (n k : ℕ) :
    Tendsto (fun m => (A.R (cell m n k)).level true) atTop (𝓝 0) := by
  simp only [A.control.levels,tripleLevels_second]
  exact rate_tendsto A.H

theorem errors_zero (m n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i x, ∀ r ∈ Icc 0 (lastStation K),
      ‖(A.R (cell m n k)).E i x r‖ < ε := by
  filter_upwards [(pair_rate_tendsto A.H n).eventually (gt_mem_nhds he)] with k hk
  intro i x r hr
  apply (A.control.errors _ i x r hr).trans
  simpa only [tripleLevels_first] using hk

end ScaleArray
end
end Tame.Ray.Box
