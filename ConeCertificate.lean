module

public import ConeAngles
public import KnotComplement

@[expose] public section
namespace Tame.Curvature
open Set Direct Triangle Model InnerProductGeometry Real Filter Topology
noncomputable section
private lemma orientedCone {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*Real.pi < visual6 v o := by
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,e⟩ := hit
  obtain ⟨ip,kp,tp,tl,sp⟩ := proper tr ht hi hj hk n e
  let a := i/k
  let u := j/k
  let z := t/k
  let w := (1-t)/k
  have ha := div_pos ip kp
  have hw := div_pos (sub_pos.mpr tl) kp
  have hz := div_pos tp kp
  have nv : Normal (u,z,w,a) := by
    change -(j/k)+t/k+(1-t)/k-i/k=1
    field_simp
    linarith
  have ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2 := by
    have f : k • v 2 = edge (v 3) (v 4) t - (i • v 0 + j • v 1) := by rw [e]; abel
    calc
      _ = k⁻¹ • (edge (v 3) (v 4) t - (i • v 0 + j • v 1)) := by
        simp only [point,u,z,w,a,div_eq_mul_inv,edge]; module
      _ = v 2 := by rw [← f,inv_smul_smul₀ kp.ne']
  have nd := coeff_normal (v 0) (v 1) (v 3) (v 4) (v 5)
  have ed := point_coeff (X:=v 5) sp
  generalize coeff (v 0) (v 1) (v 3) (v 4) (v 5) = d at nd ed
  obtain ⟨c,x,y,b⟩ := d
  obtain ⟨hb,hc,hu,hr,ht'⟩ := minors tr sp nv nd ev ed ha hw hz
  exact cone_model sp nv nd ev ed ha hb hc hw hz hu hr ht'



theorem hexagon_cone_angle {v : V6} (tr : TrefoilHexagon v) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*π < visual6 v o := by
  rcases pierced tr with h|h
  · exact orientedCone tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨o,nz,rev⟩ := orientedCone (tr.reverse.rotate 4) r
  refine ⟨o,?_,?_⟩
  · intro i
    fin_cases i
    · exact nz 2
    · exact nz 1
    · exact nz 0
    · exact nz 5
    · exact nz 4
    · exact nz 3
  simp only [visual6,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at rev ⊢
  change 4*π < angle (v 2-o) (v 1-o) + (angle (v 1-o) (v 0-o) + (angle (v 0-o) (v 5-o) + (angle (v 5-o) (v 4-o) + (angle (v 4-o) (v 3-o) + angle (v 3-o) (v 2-o))))) at rev
  change 4*π < angle (v 0-o) (v 1-o) + (angle (v 1-o) (v 2-o) + (angle (v 2-o) (v 3-o) + (angle (v 3-o) (v 4-o) + (angle (v 4-o) (v 5-o) + angle (v 5-o) (v 0-o)))))
  rw [angle_comm (v 2-o) (v 1-o),angle_comm (v 1-o) (v 0-o),angle_comm (v 0-o) (v 5-o),angle_comm (v 5-o) (v 4-o),angle_comm (v 4-o) (v 3-o),angle_comm (v 3-o) (v 2-o)] at rev
  linarith only [rev]

/-- Angular length of the radial projection, defined by its spherical polygon sums. -/
def coneAngle (K : Knot) (o : Space) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (∑ i, angle (K.curve (t i)-o) (K.curve (t (i+1))-o))

theorem cone_angle (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ o : Space, o ∉ range K.curve ∧ ENNReal.ofReal (4*π) < coneAngle K o := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K ta kn
  obtain ⟨p,nz,gt⟩ := hexagon_cone_angle tr
  have cont : ContinuousAt (visual6 (K.curve ∘ t)) p := by
    unfold visual6
    have ac (i : Fin 6) :
        ContinuousAt (fun o => angle ((K.curve ∘ t) i-o) ((K.curve ∘ t) (i+1)-o)) p :=
      (continuousAt_angle (sub_ne_zero.mpr (nz i)) (sub_ne_zero.mpr (nz (i+1)))).comp
        (f:=fun o => ((K.curve ∘ t) i-o,(K.curve ∘ t) (i+1)-o))
        (by fun_prop)
    fun_prop (disch := apply ac)
  have nh : {o | 4*π < visual6 (K.curve ∘ t) o} ∈ 𝓝 p :=
    cont.preimage_mem_nhds (Ioi_mem_nhds gt)
  obtain ⟨o,out,good⟩ := (ClassicalKnots.tame_complement_dense K ta).inter_nhds_nonempty nh
  refine ⟨o,out,lt_of_lt_of_le (b:=ENNReal.ofReal (visual6 (K.curve ∘ t) o)) ?_ ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0<4*π).trans good)).mpr good
  unfold coneAngle
  exact le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le ord (le_iSup_of_le mem le_rfl)))
end
end Tame.Curvature
#print axioms Tame.Curvature.cone_angle
