module

public import RowData

@[expose] public section

/-! The same positive margin separates both limiting station factors
from one and from one another, independently of the row and column. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split Metric
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def margin := min (A.R 0).ρ (A.R 0).σ / max (A.R 0).c (diam (range K.curve))
def upper := 1 + lastStation K / (A.R 0).c

theorem margin_pos : 0 < A.margin :=
  div_pos (lt_min A.control.pos.2.2.1 A.control.pos.2.1)
    ((A.R 0).hc.trans_le (le_max_left _ _))

private theorem denominator (t : Fin 6 → ℝ) :
    max (A.R 0).c ‖K.curve (t 3) - K.curve (t 0)‖ ∈
      Icc (A.R 0).c (max (A.R 0).c (diam (range K.curve))) := by
  refine ⟨le_max_left _ _,max_le_max le_rfl ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩

private theorem raw_bounds {m n k : ℕ} (z : (A.test m n k).S) :
    (∀ i, A.mark z i ∈ Icc (A.R 0).ρ (lastStation K)) ∧
    (A.R 0).σ ≤ |A.mark z false - A.mark z true| := by
  obtain ⟨_,_,sep,hr,hs,_,_,pr,ps⟩ := z.property
  obtain ⟨_,sig,rho,_⟩ := A.control.common (cell m n k)
  refine ⟨?_,sig.ge.trans sep⟩
  have iso := secant_isometry K (A.test m n k).ht z.val.1.1
  have mem := secant_mem K z.val.1.1
  intro i
  cases i
  · exact ⟨rho.ge.trans (counted_ge iso mem hr.1 pr),hr.2⟩
  · exact ⟨rho.ge.trans (counted_ge iso mem hs.1 ps),hs.2⟩

namespace Cluster
variable {A : ScaleArray K L} {m n : ℕ} {E : PlaneEquation A.P} {a other : ℝ}
  (c : A.Cluster m n E a other)

theorem bound (i : Bool) : A.factor c.t (c.r i) ∈ Icc (1 + A.margin) A.upper := by
  have h : c.r i ∈ Icc (A.R 0).ρ (lastStation K) :=
    isClosed_Icc.mem_of_tendsto (c.cr i)
      (Eventually.of_forall fun k => (A.raw_bounds (c.z (c.φ k))).1 i)
  have pos := A.control.pos.2.2.1.le.trans h.1
  have den := A.denominator c.t
  exact ⟨add_le_add le_rfl (div_le_div₀ pos ((min_le_left _ _).trans h.1)
    ((A.R 0).hc.trans_le den.1) den.2),
    add_le_add le_rfl (div_le_div₀ (pos.trans h.2) h.2 (A.R 0).hc den.1)⟩

theorem apart : A.margin ≤ |A.factor c.t (c.r false) - A.factor c.t (c.r true)| := by
  have sep : (A.R 0).σ ≤ |c.r false - c.r true| :=
    isClosed_Ici.mem_of_tendsto ((c.cr false).sub (c.cr true)).abs
      (Eventually.of_forall fun k => (A.raw_bounds (c.z (c.φ k))).2)
  have den := A.denominator c.t
  have pos := (A.R 0).hc.trans_le den.1
  unfold factor
  rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos pos]
  exact div_le_div₀ (abs_nonneg _) ((min_le_right _ _).trans sep) pos den.2

end Cluster
end
end Tame.Ray.Box.ScaleArray
