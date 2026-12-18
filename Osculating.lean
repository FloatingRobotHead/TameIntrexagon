module

public import CurvatureSign
public import CurvedTime
public import GridRectangle
public import FullProjection
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace Tame.Ray.Box
open Filter Topology Set
noncomputable section

/-!
# The osculating plane and independently variable collinear contacts

At a regular frame, a linear functional annihilating the tangent and
the secant also annihilates the acceleration. The determinant recording
this implication vanishes on a dense set. Its continuous extension
allows either time to be prescribed in the pair projection.
-/

private def detRow (p q r : Space →ₗ[ℝ] ℝ) (v z : Space) : Space →ₗ[ℝ] ℝ :=
  (p v * q z - p z * q v) • r +
  (q v * r z - q z * r v) • p +
  (r v * p z - r z * p v) • q

private theorem detRow_zero (p q r : Space →ₗ[ℝ] ℝ) (v z : Space) :
    detRow p q r v z v = 0 ∧ detRow p q r v z z = 0 := by
  simp only [detRow,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  constructor <;> ring

private theorem detRow_cont {X : Type*} [TopologicalSpace X]
    (p q r : Space →ₗ[ℝ] ℝ) {v z a : X → Space}
    (cv : Continuous v) (cz : Continuous z) (ca : Continuous a) :
    Continuous (fun x => detRow p q r (v x) (z x) (a x)) := by
  have cp := p.continuous_of_finiteDimensional
  have cq := q.continuous_of_finiteDimensional
  have cr := r.continuous_of_finiteDimensional
  simp only [detRow,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  exact ((((cp.comp cv).mul (cq.comp cz)).sub ((cp.comp cz).mul (cq.comp cv))).mul
    (cr.comp ca)).add ((((cq.comp cv).mul (cr.comp cz)).sub ((cq.comp cz).mul
    (cr.comp cv))).mul (cp.comp ca)) |>.add ((((cr.comp cv).mul (cp.comp cz)).sub
    ((cr.comp cz).mul (cp.comp cv))).mul (cq.comp ca))

private theorem fixed_plane {v a : Space} (nv : v ≠ 0)
    (na : a ∉ Submodule.span ℝ {v}) :
    ∃ H : Space →ₗ[ℝ] ℝ, H ≠ 0 ∧ ∀ z : Space,
      (∀ p q r : Space →ₗ[ℝ] ℝ, detRow p q r v z a = 0) → H z = 0 := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  obtain ⟨q,hq,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem na inferInstance
  have qv : q v = 0 := by
    have hv : q v ∈ Submodule.map q (Submodule.span ℝ {v}) :=
      ⟨v,Submodule.subset_span (mem_singleton _),rfl⟩
    rw [eq] at hv
    exact hv
  let g : Bool → Space := fun i => if i then v else a
  let M := Submodule.span ℝ (range g)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have dim := finrank_le_of_span_eq_top (v := g) e
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨H,hn,h⟩ := M.exists_le_ker_of_lt_top proper
  have hv : H v = 0 := h (Submodule.subset_span ⟨true,rfl⟩)
  have ha : H a = 0 := h (Submodule.subset_span ⟨false,rfl⟩)
  refine ⟨H,hn,?_⟩
  intro z det
  have zero := det p q H
  simp [detRow,hp,qv,hv,ha,hq] at zero
  exact zero

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {S : Set (FrameBase τ)} {x : FrameBase τ}

private theorem tangent_zero (h : ContDiff ℝ 2 K.curve)
    (R : RegularFamily K hw hs S) (hx : x ∈ S) (reg : RegularAt w S x)
    (H : Space →ₗ[ℝ] ℝ)
    (vt : H (deriv K.curve (clock w x 2)) = 0)
    (sec : H (K.curve (clock w x 0) - K.curve (clock w x 2)) = 0) :
    H (deriv (deriv K.curve) (clock w x 2)) = 0 := by
  by_cases hn : H = 0
  · simp [hn]
  rw [clock_vertices,clock_vertices,map_sub,sub_eq_zero] at sec
  have on (k) := K.activeImage_subset (axisLine_closed _ _) (R.active x hx k)
  have e := chord_line (on 0) (on 2) ((R.complete x hx).distinct.ne (by decide))
  have all (j) : H (vertices K w x j) = H (K.curve (clock w x 2)) := by
    rw [clock_vertices]
    have inc := on j
    rw [← e] at inc
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp inc
    have eq := congrArg H hr
    simp only [map_sub,map_smul,sec,sub_self,smul_zero] at eq
    exact sub_eq_zero.mp eq.symm
  obtain ⟨low,high⟩ := R.both_signs hx reg H _ hn all 2
  let L := LinearMap.toContinuousLinearMap H
  have df := h.differentiable (by norm_num)
  have cd : ContDiff ℝ 1 (deriv K.curve) := ContDiff.deriv' (n := 1) (by
    change ContDiff ℝ (1+1) K.curve
    norm_num
    exact h)
  have dv := cd.differentiable one_ne_zero
  have dt (y) := L.hasFDerivAt.comp_hasDerivAt y (df y).hasDerivAt
  have da (y) := L.hasFDerivAt.comp_hasDerivAt y (dv y).hasDerivAt
  have eq : deriv (L ∘ K.curve) = L ∘ deriv K.curve := funext fun y => (dt y).deriv
  let t := clock w x 2
  have zero := second_sign (f := L ∘ K.curve) (x := t)
    (fun y => (dt y).differentiableAt) (by rw [eq]; exact vt)
    (by rw [eq]; exact (da t).differentiableAt) low high
  rw [eq,(da t).deriv] at zero
  exact zero



private theorem vanish_dense {X : Type*} [TopologicalSpace X] {S : Set X} {P : Set S}
    (d : Dense P) (F : X → ℝ) (c : Continuous F)
    (f : ∀ y : S, y ∈ P → F y.val = 0) (x : X) (hx : x ∈ S) : F x = 0 := by
  have cl : IsClosed {y : S | F y.val = 0} :=
    isClosed_eq (c.comp continuous_subtype_val) continuous_const
  have sub : P ⊆ {y : S | F y.val = 0} := fun y => f y
  exact closure_minimal sub cl (d ⟨x,hx⟩)

private theorem at_every_frame (R : RegularFamily K hw hs S)
    (v z a : FrameBase τ → Space) (cv : Continuous v) (cz : Continuous z) (ca : Continuous a)
    (p q r : Space →ₗ[ℝ] ℝ)
    (s : ∀ y ∈ S, RegularAt w S y → detRow p q r (v y) (z y) (a y) = 0)
    (hx : x ∈ S) : detRow p q r (v x) (z x) (a x) = 0 := by
  exact vanish_dense R.regular (fun y => detRow p q r (v y) (z y) (a y))
    (detRow_cont p q r cv cz ca) (fun y hy => s y.val y.property hy) x hx

private theorem determinant_at_frame (R : RegularFamily K hw hs S)
    (h : ContDiff ℝ 2 K.curve) (hx : x ∈ S) (p q r : Space →ₗ[ℝ] ℝ) :
    detRow p q r (deriv K.curve (clock w x 2))
      (K.curve (clock w x 0) - K.curve (clock w x 2))
      (deriv (deriv K.curve) (clock w x 2)) = 0 := by
  have cd : ContDiff ℝ 1 (deriv K.curve) := ContDiff.deriv' (n := 1) (by change ContDiff ℝ (1+1) K.curve; norm_num; exact h)
  let v (y : FrameBase τ) := deriv K.curve (clock w y 2)
  let z (y : FrameBase τ) := K.curve (clock w y 0) - K.curve (clock w y 2)
  let a (y : FrameBase τ) := deriv (deriv K.curve) (clock w y 2)
  have cv : Continuous v := cd.continuous.comp (clock_continuous w 2)
  have cz : Continuous z :=
    (K.continuous.comp (clock_continuous w 0)).sub (K.continuous.comp (clock_continuous w 2))
  have ca : Continuous a := (cd.continuous_deriv le_rfl).comp (clock_continuous w 2)
  refine at_every_frame R v z a cv cz ca p q r ?_ hx
  intro y hy reg
  have zero := detRow_zero p q r (v y) (z y)
  exact tangent_zero h R hy reg _ zero.1 zero.2

/-- At a regular frame, the other contact can vary on a full interval
while the second contact stays fixed. An osculating plane there would
then contain that interval as well as the second contact. -/
private theorem all_rows_zero (R : RegularFamily K hw hs S) (h : ContDiff ℝ 2 K.curve)
    (hx : x ∈ S) (reg : RegularAt w S x) (z : Space) (p q r : Space →ₗ[ℝ] ℝ) :
    detRow p q r (deriv K.curve (clock w x 2)) z
      (deriv (deriv K.curve) (clock w x 2)) = 0 := by
  let v := deriv K.curve (clock w x 2)
  let a := deriv (deriv K.curve) (clock w x 2)
  let H : Space →ₗ[ℝ] ℝ :=
    { toFun := fun y => detRow p q r v y a
      map_add' := by
        intro y y'
        simp only [detRow,map_add,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply]
        ring
      map_smul' := by
        intro c y
        simp only [detRow,map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply,
          RingHom.id_apply]
        ring }
  change H z = 0
  by_contra nz
  have hn : H ≠ 0 := by intro eq; exact nz (by rw [eq]; rfl)
  let d := H (K.curve (clock w x 2))
  have near : ∀ᶠ t in 𝓝 (clock w x 0), H (K.curve t) = d := by
    filter_upwards [reg.vary 0 2 (by decide) (Eventually.of_forall fun _ => True.intro)]
      with t ht
    obtain ⟨y,hy,_,ey,ez⟩ := ht
    have zero := determinant_at_frame R h hy p q r
    rw [ey,ez] at zero
    exact sub_eq_zero.mp ((map_sub H (K.curve t) (K.curve (clock w x 2))).symm.trans zero)
  apply R.no_common_plane hx reg 0 2 (by decide) H hn d near
  unfold d
  rw [clock_vertices]

theorem RegularFamily.not_c2 (R : RegularFamily K hw hs S)
    (h : ContDiff ℝ 2 K.curve) : False := by
  letI : Nonempty S := R.nonempty.to_subtype
  obtain ⟨x,reg⟩ := R.regular.nonempty
  let i : FramePair := ⟨(0,2),by decide⟩
  have nb := mem_interior_iff_mem_nhds.mp (reg i univ univ_mem)
  rw [univ_inter] at nb
  obtain ⟨U₀,hu,V₀,hv,sub⟩ := (mem_nhds_prod_iff (x := clock w x.val 0)
    (y := clock w x.val 2)).mp nb
  obtain ⟨U,su,ou,xu⟩ := mem_nhds_iff.mp hu
  obtain ⟨V,sv,ov,xv⟩ := mem_nhds_iff.mp hv
  have rect : U ×ˢ V ⊆ pairClock w i '' S :=
    fun _ hy => sub ⟨su hy.1,sv hy.2⟩
  have thin := (R.rectangle i ⟨_,xu⟩ ⟨_,xv⟩ ou ov rect).1
  obtain ⟨u,vu,nv,na⟩ := exists_curved_local h ov ⟨_,xv⟩
    (fun W ws => thin W (fun _ hw => Or.inr (ws hw)))
  obtain ⟨y,hy,eq⟩ := rect (show (clock w x.val 0,u) ∈ U ×ˢ V from ⟨xu,vu⟩)
  have yu : clock w y 2 = u := congrArg Prod.snd eq
  obtain ⟨H,hn,all⟩ := fixed_plane nv na
  apply hn
  ext z
  apply all z
  intro p q r
  have cd : ContDiff ℝ 1 (deriv K.curve) := ContDiff.deriv' (n := 1) (by change ContDiff ℝ (1+1) K.curve; norm_num; exact h)
  let v (b : FrameBase τ) := deriv K.curve (clock w b 2)
  let a (b : FrameBase τ) := deriv (deriv K.curve) (clock w b 2)
  have cv : Continuous v := cd.continuous.comp (clock_continuous w 2)
  have ca : Continuous a := (cd.continuous_deriv le_rfl).comp (clock_continuous w 2)
  rw [← yu]
  exact at_every_frame R v (fun _ => z) a cv continuous_const ca p q r
    (fun _ h' reg' => all_rows_zero R h h' reg' z p q r) hy

/-- C² alone excludes the open-pair obstruction. Velocity and acceleration
may both vanish. Planar intervals and straight intervals are permitted. -/
theorem no_openPairs_c2 (h : ContDiff ℝ 2 K.curve) : ¬ OpenPairs K := by
  rintro ⟨τ,w,hw,hs,S,R⟩
  exact R.project.not_c2 h

end
end Tame.Ray.Box
