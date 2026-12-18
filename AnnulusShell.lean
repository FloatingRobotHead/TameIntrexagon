module

public import AnnulusBlock
public import CylinderRadius

@[expose] public section

/-! Logarithmic radius makes the standard torus shells products of a
planar square annulus and an interval. -/
namespace Tame.Cylinder
open Set Topology Real Filter
noncomputable section
local notation "P" => (ℝ × ℝ)
local notation "𝕋" => AddCircle (1:ℝ)

theorem thick_radius (x : Space) (r : ℝ) :
    x ∈ thick (ann r) r ↔ (coord x).1 ≠ 0 ∧ radius x ≤ r := by
  change ((exp (-r) ≤ ‖(coord x).1‖ ∧ ‖(coord x).1‖ ≤ exp r) ∧
    (coord x).2 ∈ Icc (-r) r) ↔ _
  rw [radius,Prod.norm_def (log ‖(coord x).1‖,(coord x).2),max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  by_cases hx : (coord x).1 = 0
  · simp [hx,not_le.mpr (exp_pos (-r))]
  have h := norm_pos_iff.mpr hx
  rw [le_log_iff_exp_le h,log_le_iff_le_exp h]
  simp only [hx,ne_eq,not_false_eq_true,true_and,mem_Icc]

theorem strict_inside {x : Space} {r : ℝ} (nz : (coord x).1 ≠ 0) (lt : radius x < r) :
    x ∈ interior (thick (ann r) r) := by
  rw [radius,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt,
    lt_log_iff_exp_lt (norm_pos_iff.mpr nz),log_lt_iff_lt_exp (norm_pos_iff.mpr nz)] at lt
  rw [thick_open]
  refine ⟨?_,lt.2⟩
  have op : IsOpen {v : P | exp (-r) < ‖v‖ ∧ ‖v‖ < exp r} :=
    (isOpen_lt continuous_const continuous_id.norm).inter
      (isOpen_lt continuous_id.norm continuous_const)
  have sub : {v : P | exp (-r) < ‖v‖ ∧ ‖v‖ < exp r} ⊆ ann r :=
    fun _ h => ⟨h.1.le,h.2.le⟩
  exact interior_maximal sub op lt.1

private def slope := log (1 / 2)
private theorem neg_slope : slope < 0 := Real.log_neg (by norm_num) (by norm_num)

private theorem tube_not_inside (u : 𝕋 → P) (nu : ∀ t, ‖u t‖ = 1)
    (op : IsOpenEmbedding (tube u 0 slope 0)) (p : Base) (r : ℝ)
    (le : r ≤ exp (slope * p.2)) :
    tube u 0 slope 0 p ∉ interior (thick (ann r) r) := by
  intro hx
  have c : Continuous (fun z : ℝ => tube u 0 slope 0 (p.1,z)) :=
    op.continuous.comp (continuous_const.prodMk continuous_id)
  have mem : ∀ᶠ z in 𝓝[<] p.2, tube u 0 slope 0 (p.1,z) ∈ interior (thick (ann r) r) :=
    c.continuousWithinAt.eventually (isOpen_interior.eventually_mem hx)
  have lt : ∀ᶠ z in 𝓝[<] p.2, z < p.2 := self_mem_nhdsWithin
  obtain ⟨z,hz,ls⟩ := (mem.and lt).exists
  have bad := ((thick_radius _ _).mp (interior_subset hz)).2
  rw [(tube_radius u nu slope (p.1,z)).2] at bad
  exact (not_lt_of_ge (bad.trans le)) (exp_lt_exp.mpr (mul_lt_mul_of_neg_left ls neg_slope))

theorem tube_shell (u : 𝕋 → P) (nu : ∀ t, ‖u t‖ = 1)
    (su : ∀ v : P, ‖v‖ = 1 → ∃ t, u t = v)
    (op : IsOpenEmbedding (tube u 0 (log (1 / 2)) 0)) :
    Shell (tube u 0 (log (1 / 2)) 0) (thick (ann 1) 1) (thick (ann (1/2)) (1/2)) := by
  have e0 : exp (slope * 0) = 1 := by simp
  have e1 : exp (slope * 1) = 1/2 := by rw [mul_one,slope,exp_log (by norm_num)]
  have eq (p : Base) (r : ℝ) : tube u 0 slope 0 p ∈ thick (ann r) r ↔ exp (slope*p.2) ≤ r := by
    rw [thick_radius,(tube_radius u nu slope p).2,and_iff_right (tube_radius u nu slope p).1]
  refine ⟨?_,fun u' => ⟨(eq (u',0) _).mpr e0.le,tube_not_inside u nu op _ _ e0.ge⟩,
    fun u' => ⟨(eq (u',1) _).mpr e1.le,tube_not_inside u nu op _ _ e1.ge⟩⟩
  ext x
  constructor
  · rintro ⟨p,⟨lo,hi⟩,rfl⟩
    exact ⟨(eq p _).mpr ((exp_le_exp.mpr (mul_le_mul_of_nonpos_left lo neg_slope.le)).trans e0.le),
      tube_not_inside u nu op p _ (e1.ge.trans (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hi neg_slope.le)))⟩
  rintro ⟨hx,hy⟩
  have nz := ((thick_radius _ _).mp hx).1
  have low : 1/2 ≤ radius x := le_of_not_gt (fun h => hy (strict_inside nz h))
  obtain ⟨p,rfl⟩ := tube_surj u su slope neg_slope.ne x nz (lt_of_lt_of_le (by norm_num) low)
  rw [(tube_radius u nu slope p).2] at low
  have cancel {x y : ℝ} (he : exp (slope*x) ≤ exp (slope*y)) : y ≤ x :=
    le_of_not_gt (fun h => he.not_gt (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h neg_slope)))
  exact ⟨p,⟨cancel (((eq p _).mp hx).trans e0.ge),cancel (e1.le.trans low)⟩,rfl⟩

end
end Tame.Cylinder
