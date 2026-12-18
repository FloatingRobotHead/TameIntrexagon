module

public import TripleArray
public import PinnedCone
public import EndGaps
public import ForcedSigns

@[expose] public section

/-! Activity at a pair of endpoints forces a positive lower bound
on the front gap or on the rear increase. This rules out both members
of either frame pair being active sufficiently far in the array. -/
namespace Tame.Ray.Box
open Set Topology Filter Split
noncomputable section
variable {K : Knot} {H : ℝ} {R : ℕ → ConeTest K} {P I J : Set Space}
    {b : ∀ n, (R n).B} {budget : ℕ → ℝ} {L : Set (Set Space)}

def Trimmed (D : ConeTest K) (P I J : Set Space) (b : D.B) : Prop :=
  ∀ z : D.S, D.base z ∈ connectedComponent b →
    WithinIntervals K D.w z.val.1 I J ∧
    ¬ ((D.base z).val 0 ∈ K.activeImage P ∧ (D.base z).val 1 ∈ K.activeImage P) ∧
    ¬ ((D.base z).val 2 ∈ K.activeImage P ∧ (D.base z).val 3 ∈ K.activeImage P)

theorem Controlled.short_front (h : Controlled (tripleLevels H) R budget L) (m n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : (R (cell m n k)).S, gap (R (cell m n k)).w z.val.1 false < ε := by
  obtain ⟨d,hd,low⟩ := h.shrink (cell m n 0) ε he
  filter_upwards [(pair_rate_tendsto H n).eventually (gt_mem_nhds hd)] with k hk
  exact fun z => low (cell m n k) (by simp) (by simpa only [tripleLevels_first] using hk)
    z.val z.property

theorem PinnedCone.trim (pin : PinnedCone (tripleLevels H) R P I J b)
    (h : Controlled (tripleLevels H) R budget L) (hH : 0 < H) :
    ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
      Trimmed (R (cell m n k)) P I J (b (cell m n k)) := by
  obtain ⟨u,hu,front⟩ := endpoint_gap_lower pin.listed pin.left
  obtain ⟨v,hv,rear⟩ := endpoint_growth_lower pin.listed pin.right
  obtain ⟨a,ha,arc⟩ := pin.arcs
  filter_upwards [(rate_tendsto H).eventually (gt_mem_nhds ha),
    (rate_tendsto H).eventually (gt_mem_nhds (half_pos hv))] with m hm small
  intro n
  filter_upwards [h.short_front m n hu,
    (pair_rate_tendsto H n).eventually (gt_mem_nhds ha)] with k short hk
  let j := cell m n k
  have levels : ∀ i, tripleLevels H j i < a := by
    intro i
    cases i
    · simpa only [j,tripleLevels_first] using hk
    simpa only [j,tripleLevels_second] using hm
  intro z hz
  obtain ⟨f0,f1,f2,f3⟩ := pin.ends j _ hz
  refine ⟨arc j levels z hz,?_,?_⟩
  · rintro ⟨x,y⟩
    exact (short z).not_ge (front (R j).ht (R j).hw (R j).hs z.val.1 ⟨f0,x⟩ ⟨f1,y⟩)
  rintro ⟨x,y⟩
  have eq := z.property.1 true
  rw [h.levels j,tripleLevels_second] at eq
  have mul := ((h.marked j).bc true z.val.1).1
  have pos : 0 < growth K (R j).hw (R j).hs z.val.1 true := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (R j).C true z.val.1 by linarith)
    exact eq.symm ▸ rate_pos hH m
  have ge := rear (R j).ht (R j).hw (R j).hs z.val.1 ⟨f2,x⟩ ⟨f3,y⟩ pos
  change rate H m < v/2 at small
  nlinarith only [ge,mul,eq,small,hv]

theorem PinnedCone.signs {T : ℕ → PairLevel} (pin : PinnedCone T R P I J b)
    (s : Series T R) (j : ℕ) (A : PlaneEquation P) : (R j).Opposite (b j) A :=
  (R j).opposite_of_universal (s.marked j).reg (pin.universal j A)

end
end Tame.Ray.Box
