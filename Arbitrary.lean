module

public import CutGeometry
public import Minors

@[expose] public section
namespace Tame.Direct
open Triangle Model Hull Set

lemma orient {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    ∃ P Q, Witness v P Q := by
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
  exact geometric_witness sp nv nd ev ed ha hb hc hw hz hu hr ht'

/-- Every embedded hexagon ambiently isotopic to either torus trefoil
has a nondegenerate segment certified by its six vertices alone. -/
theorem arbitrary_hexagon {v : V6} (tr : TrefoilHexagon v) : ∃ P Q, Witness v P Q := by
  rcases pierced tr with h|h
  · exact orient tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨P,Q,ne,g⟩ := orient (tr.reverse.rotate 4) r
  refine ⟨P,Q,ne,?_⟩
  intro H s nz m
  apply unlabel (h:=fun i => H (v i)-s) (f:=fun i => -(i+4)) _ (g H s nz m)
  right; intro i; simp only [neg_add,zero_add]

#print axioms arbitrary_hexagon
end Tame.Direct
