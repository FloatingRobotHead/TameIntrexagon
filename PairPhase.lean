module

public import PairSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# A continuous rotation angle on the open interval

Contract the interval to zero and lift the resulting homotopy through
the covering map from real angles to the unit circle. The two endpoints
are deliberately excluded from the continuity assertion. The direction
can wind infinitely often as either endpoint approaches.
-/
namespace Tame.PairArc
open Set
noncomputable section

private theorem open_angle (g : Ioo (-1:ℝ) 1 → Circle) (cg : Continuous g) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioo (-1:ℝ) 1) ∧
      ∀ x : Ioo (-1:ℝ) 1, Circle.exp (r x) = g x := by
  let S := Ioo (-1:ℝ) 1
  let o : S := ⟨0,by norm_num [S]⟩
  have inside (p : unitInterval × S) : p.1.val * p.2.val ∈ S := by
    have ht := p.1.property
    have hx := p.2.property
    change -1 < p.2.val ∧ p.2.val < 1 at hx
    change 0 ≤ p.1.val ∧ p.1.val ≤ 1 at ht
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.mpr hx)
  let φ (p : unitInterval × S) : S := ⟨_,inside p⟩
  have cφ : Continuous φ :=
    (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  let H : C(unitInterval × S, Circle) := ⟨g ∘ φ,cg.comp cφ⟩
  let h : C(S,ℝ) := ContinuousMap.const S (Complex.arg (g o))
  have start (x : S) : H (0,x) = Circle.exp (h x) := by
    have e : φ (0,x) = o := Subtype.ext (zero_mul _)
    change g (φ (0,x)) = Circle.exp (Complex.arg (g o))
    rw [e,Circle.exp_arg]
  let lifted := Circle.isCoveringMap_exp.liftHomotopy H h start
  let r (u : ℝ) := if hu : u ∈ S then lifted (1,⟨u,hu⟩) else 0
  have read (x : S) : r x = lifted (1,x) := dif_pos x.property
  refine ⟨r,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · have eq : S.domRestrict r = fun x => lifted (1,x) := funext read
    rw [eq]
    exact lifted.continuous.comp (continuous_const.prodMk continuous_id)
  intro x
  have e : φ (1,x) = x := Subtype.ext (one_mul _)
  rw [read]
  exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H h start) (1,x)).trans
    (congrArg g e)

theorem phase (f : ℝ → ℂ) (cf : Continuous f) (nz : ∀ t, f t ≠ 0 ↔ t ∈ Ioo (-1:ℝ) 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (-1:ℝ) 1) ∧
      ∀ t, Complex.exp ((θ t : ℂ)*Complex.I) * f t = (‖f t‖ : ℂ) := by
  let S := Ioo (-1:ℝ) 1
  let v (t : S) : ℂ := (‖f t‖ : ℂ) / f t
  have nv (t : S) : f t ≠ 0 := (nz t).mpr t.property
  have mag (t : S) : ‖v t‖ = 1 := by
    rw [show v t = _ / f t from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (nv t))]
  let g (t : S) : Circle := ⟨v t,mem_sphere_zero_iff_norm.mpr (mag t)⟩
  have cv : Continuous v :=
    (Complex.continuous_ofReal.comp (cf.comp continuous_subtype_val).norm).div
      (cf.comp continuous_subtype_val) nv
  have cg : Continuous g := cv.subtype_mk _
  obtain ⟨θ,cθ,eq⟩ := open_angle g cg
  refine ⟨θ,cθ,fun t => ?_⟩
  by_cases ht : t ∈ S
  · have e := congrArg (fun z : Circle => (z : ℂ)) (eq ⟨t,ht⟩)
    change Complex.exp ((θ t : ℂ)*Complex.I) = (‖f t‖ : ℂ) / f t at e
    rw [e,div_mul_cancel₀ _ ((nz t).mpr ht)]
  have zero := not_ne_iff.mp (mt (nz t).mp ht)
  simp [zero]

end
end Tame.PairArc
