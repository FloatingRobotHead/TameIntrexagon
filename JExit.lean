module

public import JAxis
public import JSlopes

@[expose] public section

/-! A fixed small negative station handles arbitrarily many returns to
the rear component. The two vertices move on the original knot. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.eventually_outside (c : Coherent A E rev P r ψ v u) (mix : MixedEnds A E rev)
    (no : ¬ HasTrefoilHexagon K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ i in atTop, (z (r.φ (ψ i))).V ∉ A.J := by
  simp only [← c.q]
  by_cases lim : K.curve (u 1) ∈ A.J
  case neg =>
    exact ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)).eventually
      (A.right_closed.isOpen_compl.eventually_mem lim)
  let U := longitudinal r.A r.W r.Z p
  let R := transverse r.W r.Z rev
  let l := along (unitAxis U)
  have hl : 0 < l U := (along_axis r.nonzero).trans_gt (norm_pos_iff.mpr r.nonzero)
  obtain ⟨j,_,pos⟩ := index_limit (w := fun _ => R) tendsto_const_nhds off
  let X := across (unitAxis U) j
  have ax : X U = 0 := across_axis r.nonzero _
  have hd : 0 < area l X U R := by
    rw [area,ax,zero_mul,sub_zero]
    exact mul_pos hl pos
  obtain ⟨D,T,t,b,hD,ct,cb,hV,hVT,ha,late⟩ := c.j_slopes mix no off hl ax hd
  obtain ⟨w,g,sub,axis⟩ := c.axis_contact hl ax hd
  obtain ⟨ε,hε,small⟩ := axis.deviation K.continuous (hV.trans hVT) D 0
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hε zero_lt_one)
  have hy := mul_neg_of_pos_of_neg hs hD
  have cuts := small s ⟨hs,(lt_min_iff.mp h).1⟩ ct cb
  simp only [mul_zero] at cuts
  have choose := negative_station_eventually K.continuous hy (tendsto_pi_nhds.mp c.cv 1)
    ct hV hVT ha (r := b) (late.mono fun _ e => ⟨e.1,e.2.1⟩)
  filter_upwards [late,c.shrinking_signs mix lim,cuts,choose] with i bounds signs cut vertex hi
  obtain ⟨_,_,le,xe,lg,xg⟩ := bounds
  obtain ⟨a,ha',q,_,xv,yv,hv,vt,slice⟩ := vertex
  obtain ⟨f,hf,root,station⟩ := cut
  obtain ⟨f',ef,sg⟩ := signs hi a (uIoo_subset_uIcc_self ha') _ ⟨f,sub hf,rfl⟩
  have sample : ArcSample K E.H l X E.d f' f' (v i 0) (v i 5) a (v i 4)
      (l (K.curve a - P)) (t i) q (b i) := by
    refine ⟨by rw [c.t],by rw [c.t]; exact xv,by rw [c.t]; exact lg,by rw [c.t]; exact xg,?_⟩
    intro y hy'
    rw [uIcc_self,mem_singleton_iff] at hy'
    exact hy'.symm ▸ sg
  have lo := le.trans_lt hD
  have sep := le.trans_lt (show D < s*D by nlinarith [(lt_min_iff.mp h).2])
  apply no
  refine sample.trefoil (u := s*D / l (K.curve (v i 0) - P)) (y := s*D) (z := 0)
    ⟨div_pos_of_neg_of_neg hy lo,(div_lt_iff_of_neg lo).mpr (by simpa using sep)⟩
    ?_ ?_ ⟨f',left_mem_uIcc,?_⟩ yv hv vt slice
  · rw [c.t,div_mul_cancel₀ _ lo.ne]
  · rw [c.t,xe,mul_zero]
  rw [ef,c.t]
  exact ⟨root,station⟩

end
end Tame.Ray.Box.Mixed.Sweep
