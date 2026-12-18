module

public import Osculating

@[expose] public section

/-! A rectangle of independently varying contacts would include a C² patch.
Restrict the determinant calculation and the two density arguments to
the preimage of that open patch under the second clock. -/
namespace Tame.Ray.Box
open Filter Topology Set
noncomputable section
namespace Patch

private theorem constant_derivative_zero {f : ℝ → Space} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : f s = f t := by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo _ _ hs ht
  · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · exact fun x hx => (hd x hx).deriv

private theorem normalized_derivative_zero {v : ℝ → Space} {x : ℝ}
    (p : Space →L[ℝ] ℝ) (nz : p (v x) ≠ 0) (hv : DifferentiableAt ℝ v x)
    (lin : deriv v x ∈ Submodule.span ℝ {v x}) :
    HasDerivAt (fun t => (p (v t))⁻¹ • v t) 0 x := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp lin
  have d : HasDerivAt v (r • v x) x := hr.symm ▸ hv.hasDerivAt
  have e := p.hasFDerivAt.comp_hasDerivAt x d
  have h := (e.inv nz).smul d
  have zero : (p (v x))⁻¹ • (r • v x) + (-p (r • v x) / p (v x) ^ 2) • v x = 0 := by
    rw [map_smul,smul_eq_mul,smul_smul,← add_smul]
    have k : (p (v x))⁻¹ * r + -(r * p (v x)) / p (v x) ^ 2 = 0 := by
      field_simp
      ring
    rw [k,zero_smul]
  exact zero ▸ (show HasDerivAt (fun t => (p (v t))⁻¹ • v t)
    ((p (v x))⁻¹ • (r • v x) + (-p (r • v x) / p (v x) ^ 2) • v x) x from h)

private theorem curved_patch {γ : ℝ → Space} (h : ContDiff ℝ 2 γ)
    {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty)
    (thin : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ P n : Space, ¬ MapsTo γ W (Ray.axisLine P n)) :
    ∃ u ∈ U, deriv γ u ≠ 0 ∧ deriv (deriv γ) u ∉ Submodule.span ℝ {deriv γ u} := by
  have c : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv (n := 1)).mp h |>.2.2
  have d : Differentiable ℝ γ := (contDiff_succ_iff_deriv (n := 1)).mp h |>.1
  have dv : Differentiable ℝ (deriv γ) := c.differentiable one_ne_zero
  obtain ⟨t,ht,hv⟩ : ∃ t ∈ U, deriv γ t ≠ 0 := by
    by_contra! all
    obtain ⟨t,ht⟩ := ne
    obtain ⟨a,b,ht,ab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds ht)
    apply thin (Ioo a b) ab isOpen_Ioo ⟨t,ht⟩ (γ t) 0
    intro y hy
    have eq : γ y = γ t := constant_derivative_zero (fun x hx =>
      (show HasDerivAt γ 0 x from (all x (ab hx)) ▸ (d x).hasDerivAt)) hy ht
    change γ y - γ t ∈ Submodule.span ℝ {(0 : Space)}
    rw [eq,sub_self]
    exact Submodule.zero_mem _
  let p : Space →L[ℝ] ℝ := innerSL ℝ (deriv γ t)
  have nz : p (deriv γ t) ≠ 0 := inner_self_ne_zero.mpr hv
  have openV : IsOpen {x | p (deriv γ x) ≠ 0} :=
    (isClosed_eq (p.continuous.comp c.continuous) continuous_const).isOpen_compl
  obtain ⟨a,b,ht',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((op.inter openV).mem_nhds (show t ∈ _ from ⟨ht,nz⟩))
  by_contra! bad
  let f (x : ℝ) := (p (deriv γ x))⁻¹ • deriv γ x
  have df (x) (hx : x ∈ Ioo a b) : HasDerivAt f 0 x := by
    have nonzero : p (deriv γ x) ≠ 0 := (sub hx).2
    apply normalized_derivative_zero p nonzero (dv x)
    apply bad _ (sub hx).1
    exact fun e => nonzero (by rw [e,map_zero])
  have vel (x) (hx : x ∈ Ioo a b) : deriv γ x = p (deriv γ x) • f t := by
    rw [← constant_derivative_zero df hx ht']
    exact (smul_inv_smul₀ (show p (deriv γ x) ≠ 0 from (sub hx).2) _).symm
  let g (x : ℝ) := γ x - p (γ x) • f t
  have dg (x) (hx : x ∈ Ioo a b) : HasDerivAt g 0 x := by
    have hk := (d x).hasDerivAt
    have hg := hk.sub ((p.hasFDerivAt.comp_hasDerivAt x hk).smul_const (f t))
    rw [sub_eq_zero.mpr (vel x hx)] at hg
    exact hg
  apply thin (Ioo a b) (fun _ hx => (sub hx).1) isOpen_Ioo ⟨t,ht'⟩ (g t) (f t)
  intro x hx
  change γ x - g t ∈ Submodule.span ℝ {f t}
  rw [← constant_derivative_zero dg hx ht']
  exact Submodule.mem_span_singleton.mpr ⟨p (γ x), (sub_sub_cancel _ _).symm⟩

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

variable {γ : ℝ → Space} {W : Set ℝ}

private theorem tangent_zero (h : ContDiff ℝ 2 γ) (op : IsOpen W) (ag : EqOn γ K.curve W)
    (xin : clock w x 2 ∈ W)
    (R : RegularFamily K hw hs S) (hx : x ∈ S) (reg : RegularAt w S x)
    (H : Space →ₗ[ℝ] ℝ)
    (vt : H (deriv γ (clock w x 2)) = 0)
    (sec : H (K.curve (clock w x 0) - K.curve (clock w x 2)) = 0) :
    H (deriv (deriv γ) (clock w x 2)) = 0 := by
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
  have cd : ContDiff ℝ 1 (deriv γ) := ContDiff.deriv' (n := 1) (by
    change ContDiff ℝ (1+1) γ
    norm_num
    exact h)
  have dv := cd.differentiable one_ne_zero
  have dt (y) := L.hasFDerivAt.comp_hasDerivAt y (df y).hasDerivAt
  have da (y) := L.hasFDerivAt.comp_hasDerivAt y (dv y).hasDerivAt
  have eq : deriv (L ∘ γ) = L ∘ deriv γ := funext fun y => (dt y).deriv
  let t := clock w x 2
  have lo : ∃ᶠ t' in 𝓝 t, (L ∘ γ) t' < (L ∘ γ) t := by
    refine (low.and_eventually (op.eventually_mem xin)).mono ?_
    intro y hy
    change H (γ y) < H (γ t)
    rw [ag hy.2,ag xin]
    exact hy.1
  have hi : ∃ᶠ t' in 𝓝 t, (L ∘ γ) t < (L ∘ γ) t' := by
    refine (high.and_eventually (op.eventually_mem xin)).mono ?_
    intro y hy
    change H (γ t) < H (γ y)
    rw [ag hy.2,ag xin]
    exact hy.1
  have zero := second_sign (f := L ∘ γ) (x := t)
    (fun y => (dt y).differentiableAt) (by rw [eq]; exact vt)
    (by rw [eq]; exact (da t).differentiableAt) lo hi
  rw [eq,(da t).deriv] at zero
  exact zero

private theorem at_every_frame (R : RegularFamily K hw hs S) (op : IsOpen W)
    (v z a : FrameBase τ → Space) (cv : Continuous v) (cz : Continuous z) (ca : Continuous a)
    (p q r : Space →ₗ[ℝ] ℝ)
    (s : ∀ y ∈ S, RegularAt w S y → clock w y 2 ∈ W → detRow p q r (v y) (z y) (a y) = 0)
    (hx : x ∈ S) (xin : clock w x 2 ∈ W) : detRow p q r (v x) (z x) (a x) = 0 := by
  by_contra nz
  have pos : IsOpen {y : FrameBase τ | detRow p q r (v y) (z y) (a y) ≠ 0} :=
    (isClosed_eq (detRow_cont p q r cv cz ca) continuous_const).isOpen_compl
  obtain ⟨y,reg,ht,hn⟩ := R.regular.exists_mem_open
    (((op.preimage (clock_continuous w 2)).inter pos).preimage continuous_subtype_val)
    ⟨⟨x,hx⟩,xin,nz⟩
  exact hn (s y.val y.property reg ht)

private theorem determinant_at_frame (R : RegularFamily K hw hs S)
    (h : ContDiff ℝ 2 γ) (op : IsOpen W) (ag : EqOn γ K.curve W)
    (xin : clock w x 2 ∈ W) (hx : x ∈ S) (p q r : Space →ₗ[ℝ] ℝ) :
    detRow p q r (deriv γ (clock w x 2))
      (K.curve (clock w x 0) - K.curve (clock w x 2))
      (deriv (deriv γ) (clock w x 2)) = 0 := by
  have cd : ContDiff ℝ 1 (deriv γ) := ContDiff.deriv' (n := 1) (by change ContDiff ℝ (1+1) γ; norm_num; exact h)
  let v (y : FrameBase τ) := deriv γ (clock w y 2)
  let z (y : FrameBase τ) := K.curve (clock w y 0) - K.curve (clock w y 2)
  let a (y : FrameBase τ) := deriv (deriv γ) (clock w y 2)
  have cv : Continuous v := cd.continuous.comp (clock_continuous w 2)
  have cz : Continuous z :=
    (K.continuous.comp (clock_continuous w 0)).sub (K.continuous.comp (clock_continuous w 2))
  have ca : Continuous a := (cd.continuous_deriv le_rfl).comp (clock_continuous w 2)
  refine at_every_frame R op v z a cv cz ca p q r ?_ hx xin
  intro y hy reg yin
  have zero := detRow_zero p q r (v y) (z y)
  exact tangent_zero h op ag yin R hy reg _ zero.1 zero.2

/-- At a regular frame, the other contact can vary on a full interval
while the second contact stays fixed. An osculating plane there would
then contain that interval as well as the second contact. -/
private theorem all_rows_zero (R : RegularFamily K hw hs S) (h : ContDiff ℝ 2 γ) (op : IsOpen W) (ag : EqOn γ K.curve W)
    (xin : clock w x 2 ∈ W)
    (hx : x ∈ S) (reg : RegularAt w S x) (z : Space) (p q r : Space →ₗ[ℝ] ℝ) :
    detRow p q r (deriv γ (clock w x 2)) z
      (deriv (deriv γ) (clock w x 2)) = 0 := by
  let v := deriv γ (clock w x 2)
  let a := deriv (deriv γ) (clock w x 2)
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
    have zero := determinant_at_frame R h op ag (by rw [ez]; exact xin) hy p q r
    rw [ey,ez] at zero
    exact sub_eq_zero.mp ((map_sub H (K.curve t) (K.curve (clock w x 2))).symm.trans zero)
  apply R.no_common_plane hx reg 0 2 (by decide) H hn d near
  unfold d
  rw [clock_vertices]

private theorem no_regular_patch (R : RegularFamily K hw hs S)
    (h : ∀ U : Set ℝ, IsOpen U → U.Nonempty → ∃ V : Set ℝ, V ⊆ U ∧ IsOpen V ∧
      V.Nonempty ∧ ∃ g : ℝ → Space, ContDiff ℝ 2 g ∧ Set.EqOn g K.curve V) : False := by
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
  obtain ⟨W,subW,op,ne,γ,hγ,ag⟩ := h V ov ⟨_,xv⟩
  have straight : ∀ Z ⊆ W, IsOpen Z → Z.Nonempty → ∀ A n : Space,
      ¬ MapsTo γ Z (axisLine A n) := by
    intro Z subZ oz nz A n arc
    apply thin Z (fun _ hz => Or.inr (subW (subZ hz))) oz nz A n
    intro t ht
    rw [← ag (subZ ht)]
    exact arc ht
  obtain ⟨u,vu,nv,na⟩ := curved_patch hγ op ne straight
  obtain ⟨y,hy,eq⟩ := rect (show (clock w x.val 0,u) ∈ U ×ˢ V from ⟨xu,subW vu⟩)
  have yu : clock w y 2 = u := congrArg Prod.snd eq
  obtain ⟨H,hn,all⟩ := fixed_plane nv na
  apply hn
  ext z
  apply all z
  intro p q r
  have cd : ContDiff ℝ 1 (deriv γ) := ContDiff.deriv' (n := 1) (by change ContDiff ℝ (1+1) γ; norm_num; exact hγ)
  let v (b : FrameBase τ) := deriv γ (clock w b 2)
  let a (b : FrameBase τ) := deriv (deriv γ) (clock w b 2)
  have cv : Continuous v := cd.continuous.comp (clock_continuous w 2)
  have ca : Continuous a := (cd.continuous_deriv le_rfl).comp (clock_continuous w 2)
  rw [← yu]
  exact at_every_frame R op v (fun _ => z) a cv continuous_const ca p q r
    (fun _ h' reg' yin => all_rows_zero R hγ op ag yin h' reg' z p q r) hy
    (by rw [yu]; exact vu)

end Patch

/-- A smooth patch inside every open time interval suffices. -/
theorem no_openPairs_dense {K : Knot} (h : ∀ U : Set ℝ, IsOpen U → U.Nonempty → ∃ V : Set ℝ, V ⊆ U ∧ IsOpen V ∧
      V.Nonempty ∧ ∃ g : ℝ → Space, ContDiff ℝ 2 g ∧ Set.EqOn g K.curve V) :
    ¬ OpenPairs K := by
  rintro ⟨τ,w,hw,hs,S,R⟩
  exact Patch.no_regular_patch R.project h

end
end Tame.Ray.Box

