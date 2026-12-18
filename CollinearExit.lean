module

public import MixedMarker
public import ArcLimit
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# An exact collinear triple with two positive departures

If the two outside hits admit a positive departure, the middle hit may
move in the plane. A point E on the same side as this displacement
suffices. All choices are made on the original curve.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle Mixed
variable {K : Knot} {J : Set (Set Space)} {A : ScaleArray K J}
  {E : PlaneEquation A.P} {rev : Bool} {L X : Space →ₗ[ℝ] ℝ}
  {w g p a b e : ℝ}

structure Collinear (A : ScaleArray K J) (E : PlaneEquation A.P)
    (L X : Space →ₗ[ℝ] ℝ) (w g p a b : ℝ) : Prop where
  axis : AxisContact K.curve L X (K.curve p) w g 0
  rear : ∀ f ∈ uIcc w g, K.curve f ∈ A.J ∧ E.H (K.curve f) = E.d
  p_on : E.H (K.curve p) = E.d
  b_on : E.H (K.curve b) = E.d
  p_pos : Access K E 1 (K.curve p)
  b_pos : Access K E 1 (K.curve b)
  ax : X (K.curve a - K.curve p) = 0
  bx : X (K.curve b - K.curve p) = 0
  va : 0 < L (K.curve a - K.curve p)
  vb : L (K.curve a - K.curve p) < L (K.curve b - K.curve p)

def Anchor (K : Knot) (A : ScaleArray K J) (E : PlaneEquation A.P) (w g p a b e : ℝ) : Prop :=
  E.H (K.curve e) = E.d ∧ K.curve e ∉ A.J ∧
    ∀ f ∈ uIcc w g, FiveOrder ![e,a,f,b,p]

private theorem order_near (ord : ∀ f ∈ uIcc w g, FiveOrder ![e,a,f,b,p]) :
    ∀ᶠ u in 𝓝 a, ∀ f ∈ uIcc w g, FiveOrder ![e,u,f,b,p] := by
  refine Arc.eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds ?_
  intro f hf
  have c : Continuous (fun z : ℝ × ℝ => ![e,z.1,z.2,b,p]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [← nhds_prod_eq]
  exact (c.tendsto (a,f)).eventually (ord f hf).stable

theorem collinear_move (mix : MixedEnds A E rev) (h : Collinear A E L X w g p a b)
    (he : Anchor K A E w g p a b e)
    (move : ∃ᶠ u in 𝓝 a, E.H (K.curve u) = E.d ∧
      0 < X (K.curve u - K.curve p) * X (K.curve e - K.curve p)) :
    HasTrefoilHexagon K := by
  let v (u : ℝ) := L (K.curve u - K.curve p)
  let x (u : ℝ) := X (K.curve u - K.curve p)
  let s := {u | E.H (K.curve u) = E.d ∧ 0 < x u * x e}
  have mem : a ∈ closure s := mem_closure_iff_frequently.mpr move
  obtain ⟨u,good,cu⟩ := mem_closure_iff_seq_limit.mp mem
  have cv : Tendsto (v ∘ u) atTop (𝓝 (v a)) :=
    (L.continuous_of_finiteDimensional.tendsto _).comp
      (((K.continuous.tendsto a).comp cu).sub_const _)
  have cx : Tendsto (x ∘ u) atTop (𝓝 (x a)) :=
    (X.continuous_of_finiteDimensional.tendsto _).comp
      (((K.continuous.tendsto a).comp cu).sub_const _)
  have cq : Tendsto (fun n => x (u n) / v (u n)) atTop (𝓝 0) := by
    have eq : x a = 0 := h.ax
    have hh := cx.div cv h.va.ne'
    change Tendsto (fun n => x (u n) / v (u n)) atTop (𝓝 (x a / v a)) at hh
    simpa only [eq,zero_div] using hh
  refine trefoil_of_deviation (H := E.H) (d := E.d) (e := e) (a := u) (b := fun _ => b)
    h.axis h.va h.vb cv tendsto_const_nhds cq tendsto_const_nhds (Eventually.frequently ?_)
  filter_upwards [cu.eventually (order_near he.2.2),cv.eventually_const_lt h.va] with n ord hv
  have hv' : 0 < v (u n) := hv
  refine ⟨⟨rfl,(div_mul_cancel₀ _ hv'.ne').symm,rfl,by rw [h.bx,zero_mul],?_⟩,?_⟩
  · intro f hf
    refine mix.signed_five (ord f hf) (h.rear f hf).1 ?_ h.p_pos
      (Or.inr ⟨h.b_pos,Or.inl he.2.1⟩)
    intro i
    fin_cases i
    · exact he.1
    · exact (good n).1
    · exact (h.rear f hf).2
    · exact h.b_on
    · exact h.p_on
  rw [sub_zero,div_mul_eq_mul_div]
  exact div_pos (good n).2 hv'

end Tame.Ray.Box.MixedEnds
