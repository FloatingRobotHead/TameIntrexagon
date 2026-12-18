module

public import HexAngles
public import FinishPlane

@[expose] public section
namespace Tame.Curvature
open Set Direct Triangle Model InnerProductGeometry
noncomputable section
private lemma orientedBound {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    4*Real.pi < turn6 v := by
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
  exact angles_model tr nv nd ev ed ha hb hc hw hz hu hr


theorem hexagon_total_curvature {v : V6} (tr : TrefoilHexagon v) : 4*Real.pi < turn6 v := by
  rcases pierced tr with h|h
  · exact orientedBound tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  have rev := orientedBound (tr.reverse.rotate 4) r
  simp only [turn6,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at rev ⊢
  change 4*Real.pi < angle (v 1-v 2) (v 0-v 1) + (angle (v 0-v 1) (v 5-v 0) + (angle (v 5-v 0) (v 4-v 5) + (angle (v 4-v 5) (v 3-v 4) + (angle (v 3-v 4) (v 2-v 3) + (angle (v 2-v 3) (v 1-v 2)))))) at rev
  change 4*Real.pi < angle (v 1-v 0) (v 2-v 1) + (angle (v 2-v 1) (v 3-v 2) + (angle (v 3-v 2) (v 4-v 3) + (angle (v 4-v 3) (v 5-v 4) + (angle (v 5-v 4) (v 0-v 5) + (angle (v 0-v 5) (v 1-v 0))))))
  have flip (a b c : Space) : angle (b-c) (a-b) = angle (b-a) (c-b) := by
    rw [←angle_neg_neg,neg_sub,neg_sub,angle_comm]
  rw [flip (v 0) (v 1) (v 2),flip (v 1) (v 2) (v 3),flip (v 2) (v 3) (v 4),flip (v 3) (v 4) (v 5),flip (v 4) (v 5) (v 0),flip (v 5) (v 0) (v 1)] at rev
  linarith

/-- Exterior-angle sum of a cyclic polygon with at least three vertices. -/
def turning {n : ℕ} (v : Fin (n+3) → Space) : ℝ :=
  ∑ i, angle (v (i+1)-v i) (v (i+2)-v (i+1))

/-- Milnor total curvature as an extended nonnegative real, allowing infinity. -/
def totalCurvature (K : Knot) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (turning (K.curve ∘ t))

theorem fary_milnor (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ENNReal.ofReal (4*Real.pi) < totalCurvature K := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K tame kn
  have h := hexagon_total_curvature tr
  have pos : 0 < turn6 (K.curve ∘ t) := (by positivity : 0<4*Real.pi).trans h
  apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff pos).mpr h)
  unfold totalCurvature
  exact le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le ord (le_iSup_of_le mem le_rfl)))
/-- A tame knot of total curvature at most four pi is an unknot. -/
theorem unknot_of_total_curvature_le (K : Knot) (ta : IsTame K)
    (h : totalCurvature K ≤ ENNReal.ofReal (4*Real.pi)) : IsUnknot (range K.curve) := by
  by_contra kn
  exact (not_lt_of_ge h) (fary_milnor K ta kn)
end
end Tame.Curvature
#print axioms Tame.Curvature.fary_milnor
