module

public import FullArcRecovered
public import ArcSegmentLift
public import ArcAxesExist
public import ArcNarrow
public import RearStation

@[expose] public section

/-! The far negative hit forces a trefoil. The strict comparison covers
all contacts of the limiting arc, even a whole interval of contacts. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 4 → ℝ} {q : Fin 6 → ℝ} {y : Fin 4 → ℝ}

theorem Track.trefoil (h : Track A E a b rev m k z x q y)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) : HasTrefoilHexagon K := by
  let u := finalTime rev a b
  let w := initialTime rev a b
  let U := K.curve u
  let V := K.curve (y 3)
  let T := K.curve (y 2)
  let W := K.curve (q 3)
  have ends (i) : Arc.Ends K E.H E.d w u (x i 3) := (h.stage i).lifts.1
  have cv : Tendsto (fun i => x i 3) atTop (𝓝 (y 3)) := tendsto_pi_nhds.mp h.lifts 3
  have hn : E.H ≠ 0 := by
    intro he
    have e := E.normalized
    rw [he,LinearMap.zero_apply] at e
    exact zero_ne_one e
  have on : E.H V = E.d := by
    have lim := ((E.H.continuous_of_finiteDimensional.comp K.continuous).tendsto _).comp cv
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => (ends i).planeV.symm)
  have hz : E.H (V-U) = 0 := by
    rw [map_sub,on,show E.H U = E.d from (ends 0).planar _ right_mem_uIcc,sub_self]
  obtain ⟨_,_,_,_,_,out,d,f,hd,hf,td,vf⟩ := h.limits only
  have ne : V-U ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply out
    change V ∈ A.I
    rw [eq]
    apply full.arc
    unfold u finalTime
    split
    · exact left_mem_Icc.mpr full.lt.le
    exact right_mem_Icc.mpr full.lt.le
  obtain ⟨F,X,fv,xv,Y,hy,fy,xy⟩ := Arc.normal_axes hn ne hz
  have ht : F (T-U) < 1 := by
    change V = U + f • (W-U) at vf
    change T = U + d • (W-U) at td
    have one := fv
    rw [vf,add_sub_cancel_left,map_smul,smul_eq_mul] at one
    have pos : 0 < F (W-U) :=
      pos_of_mul_pos_right (one.trans_gt zero_lt_one) (zero_lt_one.trans (hd.trans hf)).le
    rw [td,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact (mul_lt_mul_of_pos_right hf pos).trans_eq one
  have sep : ∀ R ∈ A.P, ∀ S ∈ A.P, F R = F S → X R = X S → R = S := by
    intro R hr S hs fr xr
    rw [E.plane] at hr hs
    exact Arc.axes_sep hn hz fv xv hy fy xy ((show E.H R = E.d from hr).trans
      (show E.H S = E.d from hs).symm) fr xr
  have station := h.rear_stations only h.blue (F := F.toLinearMap) (X := X.toLinearMap) fv xv sep
  have ok (t) (mem : t ∈ uIcc (y 0) (y 1)) (zero : X (K.curve t - U) = 0) :
      0 < F (K.curve t - U) ∧ F (K.curve t - U) < F (T-U) := by
    obtain ⟨s,hs,e⟩ := h.segment_lift full.lt t mem
    rw [e] at zero ⊢
    exact station s hs zero
  obtain ⟨r,s,t,cr,cs,ct,ord,narrow,off⟩ := h.recovered same full
  have small : Tendsto (fun i => A.narrowBound (m i) 0) atTop (𝓝 0) :=
    (A.narrowBound_zero (fun _ => 0)).comp h.mono.tendsto_atTop
  let F' (i) := (F (K.curve (x i 3)-U))⁻¹ • F
  let X' (i) := X - X (K.curve (x i 3)-U) • F' i
  refine Arc.moving_unsigned (K := K) (u := u) (w := w) (H := E.H) (d := E.d)
    cr cs ct cv fv xv ht ok ends ord small narrow ?_
  filter_upwards [(Arc.moving_axes (K := K) (u := u) cv fv xv).2.2] with i axes
  have yn : X' i Y = 1 := by
    simp [X',F',fy,xy]
  exact off i (X' i).toLinearMap Y hy yn axes.2

end
end Tame.Ray.Box.Common
