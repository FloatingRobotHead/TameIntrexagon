module

public import ConeLimit
public import ConePlanes
public import ConeGlobal

@[expose] public section

/-! From physical displacement fields to two scalar tests at the
observed stations. Neither field is allowed to use the other hit. -/
namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

def accepts (A : D.Planes) (z : D.S) :=
  D.cone (A.eqn (D.base z)).H (A.eqn (D.base z)).d z.val

theorem continuous_seen (g : Scalar D.B) (cg : ∀ i, Continuous (g i)) :
    Continuous (D.seen g) :=
  ((cg false).comp (D.base_cont.prodMk ((D.value_cont false).comp continuous_subtype_val))).prodMk
    ((cg true).comp (D.base_cont.prodMk ((D.value_cont true).comp continuous_subtype_val)))

private theorem side_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → Y} (ct : Continuous T) {p : X → Set Y}
    (lc : IsLocallyConstant p) (cl : ∀ x, IsClosed (p x)) : IsClosed {x | T x ∈ p x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, T y ∉ p x := ct.continuousAt.eventually ((cl x).isOpen_compl.mem_nhds hx)
  filter_upwards [lc.eventually_eq x,h] with y e hy
  change T y ∉ p y
  rw [show p y = p x from e]
  exact hy

theorem accepts_closed (reg : D.Regular) (A : D.Planes) (g : Scalar D.B)
    (cg : ∀ i, Continuous (g i)) : IsClosed {z : D.S | D.accepts A z (D.seen g z)} := by
  let h := fun z : D.S => fun s => (A.eqn (D.base z)).H (K.curve s) - (A.eqn (D.base z)).d
  have lc : IsLocallyConstant h := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [D.base_cont.continuousAt.eventually (A.hc.eventually_eq (D.base x)),
      D.base_cont.continuousAt.eventually (A.dc.eventually_eq (D.base x))] with y he de
    unfold h
    rw [show (A.eqn (D.base y)).H = (A.eqn (D.base x)).H from he,
      show (A.eqn (D.base y)).d = (A.eqn (D.base x)).d from de]
  apply isClosed_inCone (r := fun z : D.S => D.cols z.val) (v := D.seen g)
    (up := fun z i => upAt (h z) (D.time z.val i))
    (down := fun z i => downAt (h z) (D.time z.val i))
  · intro i
    exact continuous_iff_continuousAt.mpr fun z =>
      (D.cols_cont_at (reg.real _ z.property) i).comp continuous_subtype_val.continuousAt
  · exact D.continuous_seen g cg
  · intro i
    exact side_closed ((D.time_cont i).comp continuous_subtype_val)
      (lc.comp (fun f => closure {s | 0 < f s})) (fun _ => isClosed_closure)
  · intro i
    exact side_closed ((D.time_cont i).comp continuous_subtype_val)
      (lc.comp (fun f => closure {s | f s < 0})) (fun _ => isClosed_closure)
  · intro z
    exact cone_two_active (A.eqn (D.base z)).plane (A.on z) (A.sparse z)
      modelToCyclic modelToCyclic_injective
  · exact fun z => D.cols_independent (reg.real _ z.property)

theorem realize_field (A : D.Planes) (g : Scalar D.B) (cg : ∀ i, Continuous (g i)) :
    ∃ F : Field, (∀ i, Continuous (F i)) ∧
      ∀ z : D.S, D.target (A.eqn (D.base z)).H F z.val = D.seen g z := by
  let f := fun (i : Bool) (q : D.B × ℝ) => (D.scale i q.1.val q.2 * g i q) • (A.eqn q.1).n
  have cf : ∀ i, Continuous (f i) := fun i =>
    (((D.scale_cont i).comp (continuous_fst.subtype_val.prodMk continuous_snd)).mul (cg i)).smul
      (A.nc.continuous.comp continuous_fst)
  obtain ⟨F,cF,e⟩ := extend_normal_field D.bcompact f cf
  refine ⟨F,cF,?_⟩
  intro z
  have key (i : Bool) :
      (A.eqn (D.base z)).H (F i ((D.base z).val,D.value i z.val)) / D.distAt i z.val =
      g i (D.base z,D.value i z.val) := by
    rw [e i (D.base z)]
    simp only [f,map_smul,smul_eq_mul,(A.eqn (D.base z)).normalized,mul_one]
    exact mul_div_cancel_left₀ _ (D.distAt_ne i z.property)
  exact Prod.ext (key false) (key true)

theorem force_field (reg : D.Regular) (A : D.Planes) (g : Scalar D.B)
    (cg : ∀ i, Continuous (g i)) : ∃ z : D.S, D.accepts A z (D.seen g z) := by
  obtain ⟨F,cF,realize⟩ := D.realize_field A g cg
  obtain ⟨u,z,x,pos,_,tz,eq⟩ := reg.responsive F cF
  refine ⟨x,?_⟩
  rw [← realize x]
  exact D.cone_of_shifted F cF (A.eqn (D.base x)) (reg.real _ x.property)
    (reg.interior _ x.property) (A.on x) (A.sparse x) pos tz eq

end
end Tame.Ray.Box.ConeTest
