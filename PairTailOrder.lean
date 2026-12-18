module

public import PairTailGap

@[expose] public section

/-! Closely paired lifts put the far hit of the earlier tuple strictly
between the limiting rear arc of the later tuple and the fixed hit.
Equality of the two lifts of the fixed hit follows from injectivity
within a turn. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ} {i k : ℕ → ℕ} {δ : ℝ}

theorem RowLifts.cross_order (h : RowLifts A E m rev z P v)
    (hd : 0 < δ) (gap : ∀ᶠ n in atTop, δ < dist (v n 3) (v n 4))
    (first : StrictMono i) (cv : Tendsto (v ∘ k) atTop (𝓝 u))
    (close : ∀ᶠ n in atTop, dist (v (i n)) (v (k n)) < min δ 1 / 2) :
    ∀ᶠ n in atTop, if rev then u 3 < v (i n) 4 ∧ v (i n) 4 < u 5
      else u 5 < v (i n) 4 ∧ v (i n) 4 < u 3 := by
  have endpt : K.curve (u 5) = P := tendsto_nhds_unique
    ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv 5))
    (tendsto_const_nhds.congr (fun n => (h.data (k n)).last.symm))
  filter_upwards [close,first.tendsto_atTop.eventually gap,
    Metric.tendsto_nhds.mp cv _ (half_pos (lt_min hd zero_lt_one))] with n near sep late
  have tight : dist (v (i n)) u < min δ 1 := by
    apply (dist_triangle _ (v (k n)) _).trans_lt
    exact (add_lt_add near late).trans_eq (add_halves _)
  have a := (dist_le_pi_dist (v (i n)) u 3).trans_lt (tight.trans_le (min_le_left _ _))
  have b := (dist_le_pi_dist (v (i n)) u 5).trans_lt (tight.trans_le (min_le_right _ _))
  rw [Real.dist_eq,abs_lt] at a b
  have same : v (i n) 5 = u 5 := by
    have eq := (h.data (i n)).last.trans endpt.symm
    rcases lt_trichotomy (v (i n) 5) (u 5) with lt|eq'|gt
    · exact False.elim (knot_distinct K lt (by linarith only [b.1]) eq)
    · exact eq'
    exact False.elim (knot_distinct K gt (by linarith only [b.2]) eq.symm)
  have o := (h.data (i n)).ord
  rw [Real.dist_eq] at sep
  rw [←same]
  cases rev
  · have l := o.1 (show (3:Fin 6) < 4 by decide)
    rw [abs_of_pos (sub_pos.mpr l)] at sep
    exact ⟨o.1 (show (4:Fin 6) < 5 by decide),by linarith only [a.2,sep]⟩
  have l := o.1 (show (3:Fin 6) < 4 by decide)
  rw [abs_of_neg (sub_neg.mpr l)] at sep
  exact ⟨by linarith only [a.1,sep],o.1 (show (4:Fin 6) < 5 by decide)⟩

theorem label_frame {p : ℝ} {μ : ℕ → ℝ} {D : Space} {j : SideIndex}
    (r : Limit p rev μ z) (fixed : ∀ n, (z n).P = P)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    (line : ∀ᶠ i in atTop, P - (z (r.φ i)).A ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    (eq : ∀ n, label (z n) rev = (D,j)) :
    0 < along D (longitudinal r.A r.W r.Z p) ∧
      across D j (longitudinal r.A r.W r.Z p) = 0 ∧
      0 < area (along D) (across D j) (longitudinal r.A r.W r.Z p) (transverse r.W r.Z rev) := by
  obtain ⟨j',hj,pos⟩ := index_limit r.tracks.transverse off
  obtain ⟨n,he,ha⟩ := (hj.and_eventually (r.axis_const fixed line)).exists
  have lab := eq (r.φ n)
  rw [label,fixed,ha,he] at lab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj lab
  have hl := (norm_pos_iff.mpr r.nonzero).trans_eq (along_axis r.nonzero).symm
  have hx := across_axis r.nonzero j'
  refine ⟨hl,hx,?_⟩
  rw [area,hx,zero_mul,sub_zero]
  exact mul_pos hl pos

end
end Tame.Ray.Box.Mixed.Sweep
